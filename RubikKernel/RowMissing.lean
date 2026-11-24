module

public import RubikKernel.RowBitmap

/-! Keep just the nonempty complements of bitmap rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

structure MissingRow where
  corner : Fin 40320
  edge : Fin 40320
  mask : UInt16

@[inline] def missingRowMask (bytes : @& ByteArray) (corner edge : Fin 40320) : UInt16 :=
  (readRow bytes (rowIndex corner.val edge.val) ^^^ 4095) &&& 4095

@[inline] def collectMissingEdges (bytes : @& ByteArray) (corner : Fin 40320)
    (n : Nat) (hn : n ≤ 40320) (out : Array MissingRow) : Array MissingRow :=
  n.fold (fun i hi rows =>
    let edge : Fin 40320 := ⟨i, Nat.le_trans hi hn⟩
    let mask := missingRowMask bytes corner edge
    if mask == 0 then rows else rows.push ⟨corner, edge, mask⟩) out

def collectMissingRows (bytes : @& ByteArray) (n : Nat) (hn : n ≤ 40320) :
    Array MissingRow :=
  n.fold (fun i hi rows => collectMissingEdges bytes ⟨i, Nat.le_trans hi hn⟩ 40320 (Nat.le_refl _) rows) #[]

def missingRows (bytes : @& ByteArray) : Array MissingRow :=
  collectMissingRows bytes 40320 (Nat.le_refl _)

@[inline] def subtractRow (layer : @& ByteArray) (pull : @& RowPull) (r : MissingRow) : MissingRow :=
  let covered := pull.bits (readRow layer (pull.sourceRow r.corner r.edge))
  { r with mask := r.mask &&& (covered ^^^ 4095) }

def subtractRows (layer : @& ByteArray) (pull : @& RowPull)
    (rows : @& Array MissingRow) : Array MissingRow :=
  rows.filterMap fun r =>
    let residual := subtractRow layer pull r
    if residual.mask == 0 then none else some residual

/-- Test just the residual rows after all the remaining bitmap lookups. -/
def residualRowsCovered (layers : @& List (ByteArray × RowPull))
    (rows : @& Array MissingRow) : Bool :=
  rows.all fun r => (layers.foldl (fun residual (layer, pull) =>
    if residual.mask == 0 then residual else subtractRow layer pull residual) r).mask == 0

end Rubik.Cube.Odd.HTM.CosetBitmap
