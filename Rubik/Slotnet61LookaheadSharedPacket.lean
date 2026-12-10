module

public meta import Rubik.Slotnet61LookaheadPacket
meta import Lean

/-! Keep packed planes as Lean expressions with shared bases and omitted zero
runs. The resulting definitions are ordinary natural-number expressions. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

def packetPlane (packet : List Nat) (stage : Nat) : Nat :=
  packet[stage]?.getD 0

end Rubik.Cube.Slotnet61.Lookahead

public meta section

open Lean Elab Term Meta

namespace Rubik.LookaheadSharedPacket

def packetSpans (data : ByteArray) : Array (Nat × Nat) := Id.run do
  let mut spans := #[]
  let mut start := none
  let mut last := 0
  for i in [:data.size] do
    if data[i]! != 0 then
      match start with
      | none => start := some i
      | some lo =>
        if i - last > 64 then
          spans := spans.push (lo, last + 1)
          start := some i
      last := i
  if let some lo := start then
    spans := spans.push (lo, last + 1)
  return spans

def packetCost (spans : Array (Nat × Nat)) : Nat :=
  spans.foldl (fun size (lo, hi) => size + (hi - lo) + 24) 0

def shiftExpr (value : Expr) (bytes : Nat) : Expr :=
  if bytes = 0 then value
  else mkApp2 (mkConst ``Nat.shiftLeft) value (mkNatLit (8 * bytes))

partial def mergeSpans (data : ByteArray) (spans : Array (Nat × Nat))
    (start count : Nat) : Expr :=
  if count ≤ 1 then
    let (lo, hi) := spans[start]!
    mkNatLit (packetNat data lo 32 (hi - lo))
  else
    let mid := count / 2
    let left := mergeSpans data spans start mid
    let right := mergeSpans data spans (start + mid) (count - mid)
    let gap := spans[start + mid]!.1 - spans[start]!.1
    mkApp2 (mkConst ``Nat.lor) left (shiftExpr right gap)

def planeExpr (data : ByteArray) (spans : Array (Nat × Nat)) : Expr :=
  if spans.isEmpty then mkNatLit 0
  else shiftExpr (mergeSpans data spans 0 spans.size) spans[0]!.1

def xorBytes (data base : ByteArray) : ByteArray := Id.run do
  let mut result := ByteArray.emptyWithCapacity data.size
  for i in [:data.size] do
    result := result.push (data[i]! ^^^ base[i]!)
  return result

def readPacket (path : String) (size : Nat) : TermElabM ByteArray := do
  let data ← IO.FS.readBinFile path
  unless data.size == size do
    throwError "Incorrect size for the choice packet {path}"
  return data

unsafe def elaborateShared (path : String) (lanes stages : Nat)
    (reference : Option (String × Syntax)) (indices : Option (List Nat) := none) :
    TermElabM Expr := withoutExporting do
  let stride := (lanes + 7) / 8
  let size := stride * stages
  let data ← readPacket path size
  let nat := Lean.mkConst ``Nat
  let ref ← reference.mapM fun (p, term) => do
    let bytes ← readPacket p size
    let e ← elabTerm term (some (mkApp (mkConst ``List [.zero]) nat))
    return (bytes, e)
  let selected := indices.getD (List.range stages)
  unless selected.all (· < stages) do
    throwError "Plane index out of bounds in the choice packet {path}"
  let planes := selected.map fun j =>
    let start := j * stride
    let plane := data.extract start (start + stride)
    let spans := packetSpans plane
    match ref with
    | none => planeExpr plane spans
    | some (bytes, base) =>
      let delta := xorBytes plane (bytes.extract start (start + stride))
      let diff := packetSpans delta
      if packetCost diff + 24 < packetCost spans then
        let original := mkApp2 (mkConst ``Rubik.Cube.Slotnet61.Lookahead.packetPlane) base (mkNatLit j)
        if diff.isEmpty then original
        else mkApp2 (mkConst ``Nat.xor) original (planeExpr delta diff)
      else planeExpr plane spans
  mkListLit nat planes

syntax (name := sharedChoicePacket) "shared_choice_packet% " str num num : term
syntax (name := sharedChoicePlanes) "shared_choice_planes% " str num num "[" num,* "]" : term
syntax (name := deltaChoicePacket) "delta_choice_packet% " str num num " from " str term : term

@[term_elab sharedChoicePacket] unsafe def elabSharedChoicePacket : TermElab := fun stx _ => do
  let `(shared_choice_packet% $path:str $lanes:num $stages:num) := stx | throwUnsupportedSyntax
  elaborateShared path.getString lanes.getNat stages.getNat none

@[term_elab sharedChoicePlanes] unsafe def elabSharedChoicePlanes : TermElab := fun stx _ => do
  let `(shared_choice_planes% $path:str $lanes:num $stages:num [$selected:num,*]) := stx |
    throwUnsupportedSyntax
  elaborateShared path.getString lanes.getNat stages.getNat none
    (some (selected.getElems.toList.map (·.getNat)))

@[term_elab deltaChoicePacket] unsafe def elabDeltaChoicePacket : TermElab := fun stx _ => do
  let `(delta_choice_packet% $path:str $lanes:num $stages:num from $ref:str $base:term) := stx |
    throwUnsupportedSyntax
  elaborateShared path.getString lanes.getNat stages.getNat (some (ref.getString, base))

end Rubik.LookaheadSharedPacket

end
