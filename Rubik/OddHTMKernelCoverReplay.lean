module

public import Rubik.OddHTMCoverTable
public import Rubik.OddHTMKernelCoverData
public import Rubik.OddHTMKernelCoverXor
import Mathlib.Tactic

/-! Replay the bitmap cover on the three vertical axes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network

def rowAt (v : Fin 3) (m : EdgeMask) : Nat :=
  let a := m.toNat
  let row := coverRows[v.val][a / 128]'(by have := m.isLt; omega)
  row[a % 128]

def selected (k : CoverKey) : Bool :=
  (rowAt 0 k.1).testBit k.2.toNat

def orientation (v : Fin 3) : PositionPerm :=
  (![1, axisCycle, axisCycle⁻¹] : Fin 3 → PositionPerm) v

def axisAt (i : Nat) : Axis := if i = 0 then .x else if i = 1 then .y else .z

def axisIndex : Axis → Nat
  | .x => 0 | .y => 1 | .z => 2

def rawAxis (v : Fin 3) : Axis := axisAt rawMiddleAxis[v.val]

def rawSource (v : Fin 3) (a : Axis) : Bool := rawFlipBits[v.val].testBit (axisIndex a)

def rawAdjustment (v : Fin 3) : EdgeMask := BitVec.ofNat 12 rawFlipAdjustment[v.val]

def rawPull (v : Fin 3) (i : EdgeIndex) : EdgeIndex := rawPulls[v.val][i.val]

def pullRouteCheck (v : Fin 3) (a : Fin 32) : Bool :=
  (List.finRange 128).all fun b =>
    let m := 128 * a.val + b.val
    routeIndex coverRoutes[v.val] m == (shuffleMask (rawPull v) (BitVec.ofNat 12 m)).toNat

def rowCheck (v : Fin 3) (m : EdgeMask) : Bool :=
  rowAt v m == applyRowsRoute 4096 1 coverRoutes[v.val] (rowAt 0 (shuffleMask (rawPull v) m))

def correction (v : Fin 3) (p : PackedEdges) : EdgeMask :=
  familyFlipMask (rawSource v) p ^^^ rawAdjustment v

def coverPull (v : Fin 3) (p : PackedEdges) : Nat :=
  pullXor (correction v p).toNat (rowAt v (p.family (rawAxis v)))

def coverAt (x y : EdgeMask) : Bool :=
  if x &&& y == 0 then
    let p : PackedEdges := ⟨x, y, ~~~(x ||| y), 0⟩
    let rows := (coverPull 0 p ||| coverPull 1 p) ||| coverPull 2 p
    rows &&& evenFlipsBits == evenFlipsBits
  else true

def adjustedRow (m : EdgeMask) : Nat :=
  let a := m.toNat
  let row := adjustedCoverRows[a / 128]'(by have := m.isLt; omega)
  row[a % 128]

def adjustmentCheck (m : EdgeMask) : Bool :=
  adjustedRow m == pullXor ((~~~m) ^^^ rawAdjustment 1).toNat (rowAt 1 m)

def fastCoverAt (x y : EdgeMask) : Bool :=
  if x &&& y == 0 then
    let z := ~~~(x ||| y)
    let edgeRows := rowAt 0 y ||| adjustedRow z |||
      pullXor ((x ||| z) ^^^ rawAdjustment 2).toNat (rowAt 2 x)
    edgeRows &&& evenFlipsBits == evenFlipsBits
  else true

def viewRowsChunk (v : Fin 3) (a : Fin 32) : Bool :=
  (List.finRange 128).all fun b =>
    let m := BitVec.ofNat 12 (128 * a.val + b.val)
    if m.cpop.toNat = 4 then rowCheck v m else true

def adjustmentsChunk (a : Fin 32) : Bool :=
  (List.finRange 128).all fun b =>
    let m := BitVec.ofNat 12 (128 * a.val + b.val)
    if m.cpop.toNat = 4 then adjustmentCheck m else true

def coverCheck (i : Fin 495) : Bool :=
  (List.finRange 495).all fun j => fastCoverAt coverMiddleMasks[i.val] coverMiddleMasks[j.val]

def coverChunk (q : Fin 96) : Bool :=
  let v : Fin 3 × Fin 32 := finProdFinEquiv.symm q
  pullRouteCheck v.1 v.2 && viewRowsChunk v.1 v.2 &&
    if v.1 = 1 then adjustmentsChunk v.2 else true

end Rubik.Cube.Odd.HTM.KernelCover
