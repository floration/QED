import Lean.Data.Json.Parser
import Solutions.QEDE060.CoverCheck

open Lean QEDE060

private inductive Record where
  | plane (t : TangentGrid)
  | split (i j : Fin 5)
  | localLeaf
  | strict (planeIndex : Nat)

private def parsePlane (rows dual : Json) : Except String TangentGrid := do
  let rows ← rows.getArr?
  let dual ← dual.getArr?
  unless rows.size = 9 && dual.size = 9 do throw "a plane needs nine references and potentials"
  let references ← rows.mapM fun row => do
    let columns ← row.getArr?
    unless columns.size = 4 do throw "a reference needs four coordinates"
    columns.mapM Json.getNat?
  let potentials ← dual.mapM Json.getInt?
  return ⟨fun p i => (references[tangentColourIndex p]!)[i.val]!,
    fun p => potentials[tangentColourIndex p]!⟩

private def parseIndex (j : Json) : Except String (Fin 5) := do
  let i ← j.getNat?
  if h : i < 5 then return ⟨i, h⟩ else throw "a vertex index must be below five"

private def parseRecord (line : String) : Except String Record := do
  let a ← (← Json.parse line).getArr?
  match a.toList with
  | [.str "plane", rows, dual] => return .plane (← parsePlane rows dual)
  | [.str "split", i, j] => return .split (← parseIndex i) (← parseIndex j)
  | [.str "local"] => return .localLeaf
  | [.str "strict", i] => return .strict (← i.getNat?)
  | _ => throw "unknown or malformed certificate record"

private def compact (g : OverlapGrid) : OverlapGrid :=
  let rows := Array.ofFn fun i : Fin 5 => Array.ofFn (g.weights i)
  ⟨g.denominator, fun i j => (rows[i.val]!)[j.val]!⟩

private def replay (input : IO.FS.Stream) : IO Unit := do
  let header ← input.getLine
  match Json.parse header with
  | .ok (.arr #[.str "qed-e060", version]) =>
    unless version.getNat? == .ok 1 do throw <| IO.userError "unknown certificate version"
  | _ => throw <| IO.userError "expected the QED-E060 certificate header"
  let mut pending : List OverlapGrid := [initialOverlapGrid]
  let mut planes : Array TangentGrid := #[]
  let mut lineNo := 1
  let mut strictCount := 0
  let mut localCount := 0
  let mut splitCount := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    lineNo := lineNo + 1
    let fail := fun detail => IO.userError s!"line {lineNo}: {detail}"
    match parseRecord line with
    | .error detail => throw (fail detail)
    | .ok (.plane t) => planes := planes.push t
    | .ok record =>
      let g :: rest := pending | throw (fail "the cover is already complete")
      match record with
      | .split i j =>
        if i = j then throw (fail "the bisection vertices coincide")
        pending := compact (g.bisect j i) :: compact (g.bisect i j) :: rest
        splitCount := splitCount + 1
      | .localLeaf =>
        unless g.checkLeaf .nearUniform do throw (fail "local cell check failed")
        pending := rest
        localCount := localCount + 1
      | .strict i =>
        let some t := planes[i]? | throw (fail "unknown reference plane")
        unless g.checkLeaf (.strict t) do throw (fail "strict cell check failed")
        pending := rest
        strictCount := strictCount + 1
        if strictCount % 5000 = 0 then
          IO.eprintln s!"Checked {strictCount} strict leaves at record {lineNo}"
      | .plane _ => pure ()
  unless pending.isEmpty do throw <| IO.userError "the certificate ended before the cover was complete"
  IO.println s!"Verified {splitCount} splits, {strictCount} strict leaves and {localCount} local leaves"

def main : IO Unit := do
  replay (← IO.getStdin)
