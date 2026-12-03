# Verify QED-E060

The final Lean theorem is `OpenProblems.QEDE060.claim` in
[`research/qed-e060/VerifiedClaim.lean`](../research/qed-e060/VerifiedClaim.lean).
It proves that the probability of 3-colourability for a uniformly sampled
labelled simple 5-regular graph on $2m$ vertices tends to one as
$m$ tends to infinity.

## Full verification

Use [Elan](https://github.com/leanprover/elan) and Python 3.11 or newer. The
checkout pins Lean 4.33.1 and the Mathlib revision. From the repository root,
fetch the Mathlib build cache and run the verifier.

```sh
lake exe cache get
./verify.sh
```

The script builds `Solutions.QEDE060.Proof` and
`Solutions.QEDE060.KernelCoverGlue`, then generates and checks the overlap
cover one part at a time. A fresh replay takes many hours and uses about
3 GB of disk space for the checkpoint, in addition to the Lean and Mathlib
build files. The archive has 47,658 splits, 47,245 strict leaves and
414 near-uniform leaves. Its SHA-256, measured on the compressed file, is

```text
bfe22f155dcc59e90dded2a911ecc7f4b3da897055a52e9e40080b3613a328b0
```

```sh
shasum -a 256 research/qed-e060/GLOBAL_COVER.jsonl.gz
```

A complete replay reports `Checked 1915/1915 parts for 47659 leaves` and
`Kernel replay complete for the initial overlap grid`. It writes
`lib/QEDE060KernelReplay/Complete.olean` under the checkpoint. The final
Lean invocation checks `VerifiedClaim.lean` against that module and prints
this axiom dependency list.

```text
[propext, Classical.choice, Quot.sound]
```

## Resume a replay

The default checkpoint is `.lake/qed-e060-cover`. Rerun `./verify.sh` after
an interruption. To use an existing compatible checkpoint or put a new one
on another volume, pass a single directory path.

```sh
./verify.sh "/path/to/qed-e060-cover"
```

A relative path is resolved from the directory where you invoke the script.
Use one replay process per checkpoint. A new checkpoint directory must be
empty. The generator records the archive and generator hashes, the Lake
manifest hash, the full `lean --version` string, the hashes of the imported
Lean sources, and the replay settings in `manifest.json`. If any of these
inputs differ, use a fresh checkpoint directory. Successfully compiled parts
are reused on restart.

## Check one subtree

To check a small portion of the archive before a full run, generate the
16-leaf subtree at `RRRRRRLRRR` and check its theorem.

```sh
lake build Solutions.QEDE060.KernelCoverGlue
probe=$(mktemp -d "${TMPDIR:-/tmp}/qed-e060-smoke.XXXXXX")
python3 research/qed-e060/kernel_cover.py sample "$probe/Probe.lean" --path RRRRRRLRRR
lake env lean -R "$probe" "$probe/Probe.lean"
```

This produces a local subtree theorem and prints its axioms. Full verification
connects every subtree back to `initialOverlapGrid` and checks `claim`.

## What the verifier trusts

Python reads the archived integer witnesses, writes Lean source and manages
the checkpoint. Lean checks the small subtrees with `decide +kernel`. At
every join it verifies that the two child grids are the prescribed bisection
of the parent grid. The final module proves the cover check succeeds on the
initial grid, and the main proof applies that theorem to obtain `claim`.

On resume, Lean imports previously compiled modules. The checkpoint manifest
checks that the inputs match. Use a fresh checkpoint to audit the replay
independently, or resume from compiled modules you trust.
