module

public import Rubik.OddHTMKernelAxialInvariant
public import Rubik.PackedBitCount
import Mathlib.Tactic

/-! Intersect the recorded selection with the fixed-point equations of a symmetry. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open Network

private theorem lowerIndexBit (i : Fin 12) (n : Nat) (hn : n < 4096) :
    (flipStage i).lower.testBit n = !n.testBit i.val := by
  let d := 2 ^ i.val
  let w := 2 * d
  have hd : 0 < d := Nat.two_pow_pos _
  have hw : 0 < w := by dsimp [w]; omega
  have total : w * 2 ^ (11 - i.val) = 4096 := by
    dsimp only [w, d]
    fin_cases i <;> decide
  have hquot : n / w < 2 ^ (11 - i.val) := by
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    rwa [Nat.mul_comm, total]
  have hrem := Nat.mod_lt n hw
  have hdiv : n % w / d = n / d % 2 := by
    simp only [w]
    rw [Nat.mul_comm 2 d, Nat.mod_mul_right_div_self]
  have hlt : n % w < d ↔ n / d % 2 = 0 := by
    rw [← hdiv, Nat.div_eq_zero_iff_lt hd]
  change (spreadRows w (2 ^ (11 - i.val)) (2 ^ d - 1)).testBit n = _
  conv_lhs => rw [← Nat.div_add_mod n w]
  rw [spreadRows_testBit _ _ _ _ _ hquot hrem, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq]
  change decide (n % w < d) = !decide (n / d % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one (n / d) with h | h <;> simp [hlt, h]

/-- Each bit represents whether two specified bits of that index have the given XOR. -/
def comparisonMask (i j : Fin 12) (expected : Bool) : Nat :=
  let diff := (flipStage i).lower ^^^ (flipStage j).lower
  if expected then diff else (2 ^ 4096 - 1) ^^^ diff

theorem comparisonMask_testBit (i j : Fin 12) (b : Bool) (n : Nat) (hn : n < 4096) :
    (comparisonMask i j b).testBit n = decide ((n.testBit i.val ^^ n.testBit j.val) = b) := by
  cases b <;>
    simp only [comparisonMask, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one, hn, decide_true, lowerIndexBit _ _ hn] <;>
    cases n.testBit i.val <;> cases n.testBit j.val <;> decide

def fixedFlipMask (r : AxialRecord) (m : EdgeMask) : Nat :=
  (List.finRange 12).foldr (fun i rest =>
    comparisonMask i r.edgePull[i.val] ((r.adjust m).getLsbD i.val) &&& rest) (2 ^ 4096 - 1)

theorem fixedFlipMask_testBit (r : AxialRecord) (m f : EdgeMask) :
    (fixedFlipMask r m).testBit f.toNat = decide (r.shuffle f ^^^ r.adjust m = f) := by
  let step (i : Fin 12) (rest : Nat) :=
    comparisonMask i r.edgePull[i.val] ((r.adjust m).getLsbD i.val) &&& rest
  have eqBit (i : Fin 12) : (step i (2 ^ 4096 - 1)).testBit f.toNat =
      decide ((r.shuffle f ^^^ r.adjust m).getLsbD i.val = f.getLsbD i.val) := by
    simp only [step, Nat.testBit_and, Nat.testBit_two_pow_sub_one, f.isLt, decide_true, Bool.and_true,
      comparisonMask_testBit _ _ _ _ f.isLt, BitVec.getLsbD_xor]
    have hs : (r.shuffle f).getLsbD i.val = f.getLsbD (r.edgePull[i.val]).val := by
      unfold AxialRecord.shuffle
      exact shuffleMask_bit (i := i) ..
    rw [hs]
    change decide ((f.getLsbD i.val ^^ f.getLsbD (r.edgePull[i.val]).val) = (r.adjust m).getLsbD i.val) = _
    cases f.getLsbD i.val <;> cases f.getLsbD (r.edgePull[i.val]).val <;>
      cases (r.adjust m).getLsbD i.val <;> decide
  have hFold (indices : List (Fin 12)) : (indices.foldr step (2 ^ 4096 - 1)).testBit f.toNat =
      indices.all fun i => decide ((r.shuffle f ^^^ r.adjust m).getLsbD i.val = f.getLsbD i.val) := by
    induction indices with
    | nil => simp only [List.foldr_nil, List.all_nil, Nat.testBit_two_pow_sub_one, f.isLt, decide_true]
    | cons i is ih =>
      have hb := eqBit i
      simp only [step, List.foldr_cons, List.all_cons, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        f.isLt, decide_true, Bool.and_true, ih] at hb ⊢
      rw [hb]
  rw [fixedFlipMask, hFold]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  exact ⟨fun h => BitVec.eq_of_getLsbD_eq (fun i hi => h ⟨i, hi⟩), fun h i => congrArg (·.getLsbD i.val) h⟩

def fixedEdgeRow (r : AxialRecord) (m : EdgeMask) : Nat :=
  if r.shuffle m = m then maskedRow m &&& fixedFlipMask r m else 0

theorem fixedEdgeRow_testBit (r : AxialRecord) (m f : EdgeMask) :
    (fixedEdgeRow r m).testBit f.toNat = true ↔
      f ∈ flipMasks ∧ selected (m, f) = true ∧ r.edge m f = (m, f) := by
  by_cases hm : r.shuffle m = m <;>
    simp [fixedEdgeRow, hm, maskedRow, Nat.testBit_and, evenFlipsBits_testBit, fixedFlipMask_testBit,
      mem_flipMasks_iff_even, selected, AxialRecord.edge, and_assoc, and_left_comm]

end Rubik.Cube.Odd.HTM.KernelCover
