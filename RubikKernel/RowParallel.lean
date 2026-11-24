module

public import RubikKernel.RowBitmap
import Init.Omega

/-! Split a row pass into independent, contiguous ranges of corner coordinates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

abbrev cornersPerBlock : Nat := 1680

def gatherCornerBlock (pulls : @& List RowPull) (bytes : @& ByteArray)
    (first count : Nat) (h : first + count ≤ 40320) : ByteArray :=
  count.fold (fun c hc out =>
    appendRows 40320 (gatherRow pulls bytes ⟨first + c, Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _) h⟩) out)
    (ByteArray.emptyWithCapacity (2 * (count * 40320)))

def gatherRowBlock (pulls : @& List RowPull) (bytes : @& ByteArray) (i : Fin 24) : ByteArray :=
  gatherCornerBlock pulls bytes (i.val * cornersPerBlock) cornersPerBlock (by
    have := i.isLt
    unfold cornersPerBlock
    omega)

def gatherRowsParallel (pulls : @& List RowPull) (bytes : @& ByteArray) : ByteArray :=
  let blocks := Vector.ofFn fun i : Fin 24 =>
    Task.spawn (fun () => gatherRowBlock pulls bytes i)
  (24 : Nat).fold (fun i _ out => out ++ blocks[i].get)
    (ByteArray.emptyWithCapacity (2 * rowCount))

end Rubik.Cube.Odd.HTM.CosetBitmap
