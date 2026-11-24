module

public import Rubik.OddHTMDensePhaseTwo
public import RubikKernel.VectorRank
import Mathlib.Tactic

/-! The factorial coordinates of a permutation can be computed directly
from its vector of images. This avoids repeatedly evaluating the composed
equivalences of the mathematical codec. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

private theorem rankFactorial_eq (n : Nat) : rankFactorial n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rankFactorial, ih, Nat.factorial_succ]

private theorem permIndex_decomposed (n : Nat) (a : Fin (n + 1)) (p : Equiv.Perm (Fin n)) :
    ((permIndex (n + 1)) (Equiv.Perm.decomposeFin.symm (a, p))).val =
      ((permIndex n) p).val + n.factorial * a.val := by
  simp only [permIndex, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  rfl

private theorem swap_zero_digit {n : Nat} (a : Fin (n + 1)) (j : Fin n) :
    (Equiv.swap 0 a j.succ).val = (if j.val + 1 == a.val then 0 else j.val + 1) := by
  by_cases h : j.succ = a
  · subst a
    simp [Equiv.swap_apply_right]
  · have hv : j.val + 1 ≠ a.val := fun he => h (Fin.ext he)
    simp [Equiv.swap_apply_def, Fin.succ_ne_zero, h, hv]

theorem rankImages_perm (n : Nat) (p : Equiv.Perm (Fin n)) :
    rankImages n (Vector.ofFn fun i => (p i).val) = ((permIndex n) p).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨⟨head, tail⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
    have hzero (h : 0 < n + 1) :
        (Equiv.Perm.decomposeFin.symm (head, tail) ⟨0, h⟩).val = head.val :=
      congrArg Fin.val (Equiv.Perm.decomposeFin_symm_apply_zero head tail)
    simp only [rankImages, rankFactorial_eq, Vector.getElem_ofFn, hzero, permIndex_decomposed]
    have htail : (Vector.ofFn fun i : Fin n =>
        let y := (Equiv.Perm.decomposeFin.symm (head, tail) i.succ).val
        (if y == 0 then head.val else y) - 1) =
        Vector.ofFn (fun i => (tail i).val) := by
      congr 1
      funext i
      rw [Equiv.Perm.decomposeFin_symm_apply_succ, swap_zero_digit]
      by_cases h : (tail i).val + 1 = head.val
      · simp [← h]
      · simp [h]
    rw [← ih tail]
    exact congrArg (fun images => rankImages n images + n.factorial * head.val) htail

theorem unrankImages_perm (n : Nat) (p : Equiv.Perm (Fin n)) :
    unrankImages n ((permIndex n) p).val = Vector.ofFn (fun i => (p i).val) := by
  induction n with
  | zero =>
    apply Vector.ext
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨⟨head, tail⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective p
    simp only [unrankImages, rankFactorial_eq, permIndex_decomposed, Nat.add_mul_div_left _ _ (Nat.factorial_pos n),
      Nat.div_eq_of_lt ((permIndex n) tail).isLt, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ((permIndex n) tail).isLt, ih]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
    · simp only [Fin.cases_succ, Vector.getElem_ofFn, Fin.eta,
        Equiv.Perm.decomposeFin_symm_apply_succ, swap_zero_digit]

theorem unrankImages_correct (n : Nat) (i : Fin n.factorial) :
    unrankImages n i.val = Vector.ofFn (fun j => (((permIndex n).symm i) j).val) := by
  simpa only [Equiv.apply_symm_apply] using unrankImages_perm n ((permIndex n).symm i)

end Rubik.Cube.Odd.HTM
