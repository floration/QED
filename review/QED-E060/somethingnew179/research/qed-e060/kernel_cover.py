#!/usr/bin/env python3
"""Generate and resume Lean kernel checks for the archived overlap cover."""

import argparse
from dataclasses import dataclass
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
IMPORT = "Solutions.QEDE060.KernelCoverGlue"
NAMESPACE = "QEDE060KernelReplay"
INITIAL_GRID = (6, (
    (0, 0, 0, 3, 3, 0), (0, 0, 0, 0, 6, 0), (0, 2, 2, 0, 0, 2),
    (0, 0, 3, 0, 0, 3), (0, 0, 0, 0, 0, 6),
))


@dataclass(slots=True)
class Node:
    leaves: int
    strict: int
    plane: int | None = None
    pair: tuple[int, int] | None = None
    left: "Node | None" = None
    right: "Node | None" = None


def parse_archive(archive):
    planes = []
    with gzip.open(archive, "rt", encoding="utf-8") as stream:
        records = iter(map(json.loads, stream))
        if next(records, None) != ["qed-e060", 1]:
            raise ValueError("unrecognized certificate header")

        def read_node():
            row = next(records, None)
            while row and row[0] == "plane":
                if (len(row) != 3 or len(row[1]) != 9 or len(row[2]) != 9
                        or any(len(coords) != 4 for coords in row[1])
                        or any(type(value) is not int or value < 0
                               for coords in row[1] for value in coords)
                        or any(type(value) is not int for value in row[2])):
                    raise ValueError("invalid plane record")
                planes.append((row[1], row[2]))
                row = next(records, None)
            if row == ["local"]:
                return Node(1, 0)
            if row and row[0] == "strict" and len(row) == 2:
                plane = row[1]
                if type(plane) is not int or not 0 <= plane < len(planes):
                    raise ValueError(f"unknown plane index {plane}")
                return Node(1, 1, plane=plane)
            if row and row[0] == "split" and len(row) == 3:
                i, j = row[1:]
                if any(type(x) is not int or not 0 <= x < 5 for x in (i, j)) or i == j:
                    raise ValueError(f"invalid split vertices {(i, j)}")
                # The archive visits the child replacing vertex j first.
                right, left = read_node(), read_node()
                return Node(left.leaves + right.leaves, left.strict + right.strict,
                            pair=(i, j), left=left, right=right)
            raise ValueError(f"invalid or missing tree record {row}")

        root = read_node()
        if next(records, None) is not None:
            raise ValueError("extra records after the cover")
    return root, planes


def bisect(grid, i, j):
    denominator, weights = grid
    midpoint = tuple(a + b for a, b in zip(weights[i], weights[j], strict=True))
    return 2 * denominator, tuple(midpoint if k == i else tuple(2 * a for a in row)
                                  for k, row in enumerate(weights))


def select_subtree(root, path):
    grid = INITIAL_GRID
    for symbol in path:
        if root.pair is None or symbol not in "LR":
            raise ValueError(f"invalid path {path!r}")
        i, j = root.pair
        if symbol == "L":
            root, grid = root.left, bisect(grid, i, j)
        else:
            root, grid = root.right, bisect(grid, j, i)
    return root, grid


def sample_path(root, least, most, path=""):
    if least <= root.leaves <= most and root.strict == root.leaves:
        return path
    if root.pair is None or root.leaves < least:
        return None
    for letter, child in (("R", root.right), ("L", root.left)):
        found = sample_path(child, least, most, path + letter)
        if found is not None:
            return found
    return None


def array_literal(values):
    return "#[" + ", ".join(array_literal(v) if isinstance(v, (tuple, list)) else str(v)
                            for v in values) + "]"


def grid_literal(grid):
    return f"overlapGridFromRows {grid[0]} {array_literal(grid[1])}"


def tree_literal(node, planes_used):
    if node.pair is not None:
        i, j = node.pair
        return (f".split {i} {j} ({tree_literal(node.left, planes_used)}) "
                f"({tree_literal(node.right, planes_used)})")
    if node.plane is None:
        return ".leaf .nearUniform"
    planes_used.add(node.plane)
    return f".leaf (.strict plane{node.plane})"


def plane_definitions(ids, planes):
    for i in sorted(ids):
        x, w = planes[i]
        yield f"private def plane{i} : TangentGrid := tangentGridFromRows {array_literal(x)} {array_literal(w)}"


def module_body(definitions, imports=()):
    return "\n".join((f"import {IMPORT}", *(f"import {x}" for x in imports),
                      "", f"namespace {NAMESPACE}", "open QEDE060", "",
                      "set_option maxRecDepth 30000", "set_option maxHeartbeats 0", "",
                      *definitions, "", f"end {NAMESPACE}", ""))


def sample(root, planes, output, path, least, most):
    if path is None:
        path = sample_path(root, least, most)
        if path is None:
            raise ValueError(f"no all-strict subtree with {least}–{most} leaves")
    node, grid = select_subtree(root, path)
    if node.leaves > most:
        raise ValueError("sample exceeds the configured leaf limit")
    used = set()
    tree = tree_literal(node, used)
    body = (*plane_definitions(used, planes),
            f"def grid : OverlapGrid := {grid_literal(grid)}",
            f"def cover : CoverTree OverlapLeaf := {tree}",
            "theorem checked : checkOverlapCover cover grid = true := by decide +kernel",
            "#print axioms checked")
    output.write_text(module_body(body), encoding="utf-8")
    print(f"Sample {path or 'root'}: {node.leaves} leaves ({node.strict} strict), denominator {grid[0]}")


@dataclass(slots=True)
class Unit:
    index: int
    grid: tuple | None
    node: Node
    children: tuple["Unit", "Unit"] | None
    part: int = -1


def make_parts(root, grid, subtree_leaves, part_limit, initial):
    parts = [[]]
    units = 0
    load = 0

    def visit(node, grid, top=False):
        nonlocal units, load
        children = None
        cost = node.leaves
        if node.leaves > subtree_leaves:
            i, j = node.pair
            children = (visit(node.left, bisect(grid, i, j)),
                        visit(node.right, bisect(grid, j, i)))
            cost = 1
        if load + cost > part_limit:
            parts.append([])
            load = 0
        unit = Unit(units, None if top and initial else grid, node, children, len(parts) - 1)
        units += 1
        load += cost
        parts[-1].append(unit)
        return unit

    top = visit(root, grid, top=True)
    return parts, top


def part_name(i):
    return f"Part{i:05d}"


def part_source(units, planes):
    used = set()
    imports = set()
    definitions = []
    for unit in units:
        name = f"node{unit.index}"
        grid = "initialOverlapGrid" if unit.grid is None else grid_literal(unit.grid)
        definitions.append(f"def {name}Grid : OverlapGrid := {grid}")
        if unit.children is None:
            expr = tree_literal(unit.node, used)
            proof = "by decide +kernel"
        else:
            left, right = unit.children
            imports.update(child.part for child in unit.children if child.part != unit.part)
            i, j = unit.node.pair
            expr = f".split {i} {j} node{left.index}Tree node{right.index}Tree"
            proof = (f"kernelCoverJoin (by decide +kernel) (by decide +kernel) (by decide +kernel) "
                     f"node{left.index}Checked node{right.index}Checked")
        definitions.append(f"def {name}Tree : CoverTree OverlapLeaf := {expr}")
        definitions.append(
            f"theorem {name}Checked : checkOverlapCover {name}Tree {name}Grid = true := {proof}\n")
    return module_body((*plane_definitions(used, planes), *definitions),
                       (f"{NAMESPACE}.{part_name(i)}" for i in sorted(imports)))


def final_source(unit):
    name = f"node{unit.index}"
    grid = "initialOverlapGrid" if unit.grid is None else f"{name}Grid"
    body = (f"def cover : CoverTree OverlapLeaf := {name}Tree",
            f"theorem checked : checkOverlapCover cover {grid} = true := {name}Checked",
            "#print axioms checked")
    return module_body(body, (f"{NAMESPACE}.{part_name(unit.part)}",))


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def source_hashes():
    pending = [IMPORT]
    hashes = {}
    while pending:
        module = pending.pop()
        if module in hashes:
            continue
        path = REPO / (module.replace(".", "/") + ".lean")
        hashes[module] = sha256(path)
        pending.extend(line.split()[1] for line in path.read_text(encoding="utf-8").splitlines()
                       if line.startswith("import Solutions."))
    return hashes


def replay(args, root, planes):
    env = os.environ.copy()
    if not env.get("LEAN_PATH"):
        raise ValueError("run replay through lake env")
    node, grid = select_subtree(root, args.path)
    parts, top = make_parts(node, grid, args.subtree_leaves, args.part_limit, not args.path)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    manifest_data = {
        "archive_sha256": sha256(args.archive), "generator_sha256": sha256(Path(__file__)),
        "lake_manifest_sha256": sha256(REPO / "lake-manifest.json"),
        "lean_version": version, "lean_sources": source_hashes(), "path": args.path,
        "subtree_leaves": args.subtree_leaves, "part_limit": args.part_limit,
        "strict": node.strict, "local": node.leaves - node.strict, "parts": len(parts),
    }

    destination = args.output.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    manifest = destination / "manifest.json"
    pending_manifest = manifest.with_suffix(".pending.json")
    if manifest.exists():
        if json.loads(manifest.read_text(encoding="utf-8")) != manifest_data:
            raise ValueError("replay inputs changed; use a fresh output directory")
    else:
        if any(path != pending_manifest for path in destination.iterdir()):
            raise ValueError("new replay requires an empty output directory")
        pending_manifest.write_text(json.dumps(manifest_data, indent=2, sort_keys=True) + "\n",
                                    encoding="utf-8")
        pending_manifest.replace(manifest)

    source_root = destination / "src"
    library_root = destination / "lib"
    for directory in (source_root, library_root):
        (directory / NAMESPACE).mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = os.pathsep.join((str(library_root), env["LEAN_PATH"]))

    def compile_module(name, source):
        path = source_root / NAMESPACE / (name + ".lean")
        path.write_text(source, encoding="utf-8")
        target = library_root / NAMESPACE / (name + ".olean")
        temporary = target.with_suffix(".pending.olean")
        started = time.monotonic()
        subprocess.run(["lean", "-R", str(source_root), str(path), "-o", str(temporary)],
                       env=env, cwd=REPO, check=True)
        temporary.replace(target)
        print(f"Checked {name} in {time.monotonic() - started:.2f}s", flush=True)

    checked = 0
    created = 0
    for i, units in enumerate(parts):
        name = part_name(i)
        if not (library_root / NAMESPACE / (name + ".olean")).is_file():
            if args.max_modules is not None and created >= args.max_modules:
                break
            compile_module(name, part_source(units, planes))
            created += 1
        checked += 1
    print(f"Checked {checked}/{len(parts)} parts for {node.leaves} leaves", flush=True)
    if checked == len(parts):
        if not (library_root / NAMESPACE / "Complete.olean").is_file() and (
                args.max_modules is None or created < args.max_modules):
            compile_module("Complete", final_source(top))
        if (library_root / NAMESPACE / "Complete.olean").is_file():
            print(f"Kernel replay complete for {args.path or 'the initial overlap grid'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=HERE / "GLOBAL_COVER.jsonl.gz")
    modes = parser.add_subparsers(dest="mode", required=True)
    probe = modes.add_parser("sample", help="write one small standalone Lean subtree check")
    probe.add_argument("output", type=Path)
    probe.add_argument("--path")
    probe.add_argument("--min-leaves", type=int, default=12)
    probe.add_argument("--max-leaves", type=int, default=16)
    resume = modes.add_parser("replay", help="build or resume modular proofs")
    resume.add_argument("output", type=Path)
    resume.add_argument("--path", default="")
    resume.add_argument("--subtree-leaves", type=int, default=16)
    resume.add_argument("--part-limit", type=int, default=32)
    resume.add_argument("--max-modules", type=int)
    args = parser.parse_args()
    if args.mode == "sample" and not 1 <= args.min_leaves <= args.max_leaves:
        parser.error("require 1 <= min-leaves <= max-leaves")
    if args.mode == "replay" and (not 1 <= args.subtree_leaves <= args.part_limit or
                                  args.max_modules is not None and args.max_modules < 1):
        parser.error("require 1 <= subtree-leaves <= part-limit and positive max-modules")
    root, planes = parse_archive(args.archive)
    if args.mode == "sample":
        sample(root, planes, args.output, args.path, args.min_leaves, args.max_leaves)
    else:
        replay(args, root, planes)


if __name__ == "__main__":
    main()
