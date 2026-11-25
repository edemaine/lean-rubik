module

public import Rubik.OddHTMRoutedPhaseRawMixed

/-! Extend an already checked layer by a sparse patch. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def RawMixedRow.union (left right : RawMixedRow) : RawMixedRow :=
  (left.1 ||| right.1, Vector.ofFn fun lane => left.2[lane.val] ||| right.2[lane.val])

theorem RawMixedRow.union_sound {left right : RawMixedRow} {radius : Nat} {corner : Fin 40320}
    (hl : left.Sound radius corner) (hr : right.Sound radius corner) :
    (left.union right).Sound radius corner := by
  constructor
  · intro g hc marked
    change (left.1 ||| right.1).testBit _ = true at marked
    rw [Nat.testBit_or] at marked
    exact (Bool.or_eq_true_iff.mp marked).elim (hl.1 g hc) (hr.1 g hc)
  · intro g hc marked
    let lane := (PairedPhaseTwo.coords g).2.2
    change Nat.testBit
      ((Vector.ofFn fun i : Fin 24 => left.2[i.val] ||| right.2[i.val])[lane.val])
      (rawEdgeRank g).val = true at marked
    simp only [Vector.getElem_ofFn, Nat.testBit_or] at marked
    exact (Bool.or_eq_true_iff.mp marked).elim (hl.2 g hc) (hr.2 g hc)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
