module

public import Rubik.Slotnet61ChoiceDistribution
public import Rubik.Slotnet61SampleRows
import Mathlib.Tactic

/-! In a fixed column, each row's rare decision has its certified
probability when the even wire permutation for that row is sampled. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

private theorem orbitColor_of_wire_action {m : ℕ} (d e : Fin (m + 1)) (u : List (Move m))
    (q : State m) (p : Equiv.Perm (Fin 24))
    (h : ∀ i, eval permutation u (speffz e d i) = speffz e d (p i)) :
    faceIndex ∘ orbitColor e d (execute u q) = (faceIndex ∘ orbitColor e d q) ∘ p.symm := by
  funext i
  have hperm := h (p.symm i)
  rw [Equiv.apply_symm_apply] at hperm
  have he := (Equiv.symm_apply_eq _).mpr hperm.symm
  change faceIndex (q ((eval permutation u).symm (speffz e d i))) =
    faceIndex (q (speffz e d (p.symm i)))
  rw [he]

private theorem sampled_test_rate (test : BalancedColoring → Bool) (p : ℝ)
    (hrate : ((Finset.univ.filter fun q : BalancedColoring => test q).card : ℝ) ≤
      p * Fintype.card BalancedColoring)
    (q : BalancedColoring) (after : Equiv.Perm BalancedColoring) :
    ((Finset.univ.filter fun a : EvenWires => test (after (recolor q a⁻¹))).card : ℝ) ≤
      p * Fintype.card EvenWires := by
  let invert : Equiv.Perm EvenWires := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  let predicate := fun r : BalancedColoring => test (after r)
  have h := recolor_filter_card q predicate
  have hinv := filter_card_equiv invert (fun a => predicate (recolor q a))
  have hafter := filter_card_equiv after test
  change (Finset.univ.filter fun a : EvenWires => test (after (recolor q a⁻¹))).card = _ at hinv
  rw [← hinv] at h
  change (Finset.univ.filter fun r : BalancedColoring => predicate r).card = _ at hafter
  rw [hafter] at h
  have he : ((Finset.univ.filter fun a : EvenWires => test (after (recolor q a⁻¹))).card : ℝ) *
      Fintype.card BalancedColoring =
      ((Finset.univ.filter fun q : BalancedColoring => test q).card : ℝ) *
      Fintype.card EvenWires := by exact_mod_cast h
  have hp : 0 < (Fintype.card BalancedColoring : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨q⟩
  apply le_of_mul_le_mul_right _ hp
  rw [he, mul_right_comm p]
  exact mul_le_mul_of_nonneg_right hrate (by positivity)

/-- Fix the column's permutation. The event on this cell then depends
only on the row's permutation, with the same rarity as in a uniform
balanced coloring. -/
theorem test_given_column {m : ℕ} (predicate : BalancedColoring → Bool) (p : ℝ)
    (hrate : ((Finset.univ.filter fun q : BalancedColoring => predicate q).card : ℝ) ≤
      p * Fintype.card BalancedColoring)
    (d e : Fin m) (hne : d ≠ e)
    (q : State m) (color : BalancedColoring)
    (hcolor : color.val = faceIndex ∘ orbitColor e.succ d.succ q) (fixed : EvenWires) :
    ∃ test : EvenWires → Bool,
      ((Finset.univ.filter fun a => test a).card : ℝ) ≤ p * Fintype.card EvenWires ∧
      ∀ (choices : Fin m → EvenWires), choices e = fixed →
        ∀ result : BalancedColoring,
          result.val = faceIndex ∘ orbitColor e.succ d.succ (execute (sampleRows choices) q) →
          predicate result = test (choices d) := by
  obtain ⟨p, h | h⟩ := sampleRows_given_column d e hne fixed
  · refine ⟨fun a => predicate (permuteColoring p.symm (recolor color a⁻¹)),
      sampled_test_rate predicate _ hrate color (permuteColoring p.symm), ?_⟩
    intro choices he result hr
    have hresult := orbitColor_of_wire_action d.succ e.succ (sampleRows choices) q
      (p * (choices d).val) (h choices he)
    have heq : result = permuteColoring p.symm (recolor color (choices d)⁻¹) := by
      apply Subtype.ext
      rw [hr, hresult, ← hcolor]
      rfl
    rw [heq]
  · refine ⟨fun a => predicate (recolor (permuteColoring p.symm color) a⁻¹),
      sampled_test_rate predicate _ hrate (permuteColoring p.symm color) (Equiv.refl _), ?_⟩
    intro choices he result hr
    have hresult := orbitColor_of_wire_action d.succ e.succ (sampleRows choices) q
      ((choices d).val * p) (h choices he)
    have heq : result = recolor (permuteColoring p.symm color) (choices d)⁻¹ := by
      apply Subtype.ext
      rw [hr, hresult, ← hcolor]
      rfl
    rw [heq]

theorem rareBit_given_column {m : ℕ} (stage : Fin 61) (d e : Fin m) (hne : d ≠ e)
    (q : State m) (color : BalancedColoring)
    (hcolor : color.val = faceIndex ∘ orbitColor e.succ d.succ q) (fixed : EvenWires) :
    ∃ test : EvenWires → Bool,
      ((Finset.univ.filter fun a => test a).card : ℝ) ≤ rareRate stage * Fintype.card EvenWires ∧
      ∀ (choices : Fin m → EvenWires), choices e = fixed →
        ∀ result : BalancedColoring,
          result.val = faceIndex ∘ orbitColor e.succ d.succ (execute (sampleRows choices) q) →
          rareBit stage result = test (choices d) :=
  test_given_column (rareBit stage) _ (rareBit_rate stage) d e hne q color hcolor fixed

end Rubik.Cube.Slotnet61
