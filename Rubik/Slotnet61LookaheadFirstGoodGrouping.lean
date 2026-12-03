module

public import Rubik.Slotnet61LookaheadFirstGoodCensus
import Mathlib.Tactic

/-! Aggregate splitter and finisher counts over groups of multi-route cuts. -/

public section

open Finset

namespace Rubik.Cube.Slotnet61.Lookahead

/-- When both finalists use the same bit, none of the overlaps affect its count. -/
theorem splitterCensus_same_bit (a b : StandardBadSets) (bit : Bool) :
    splitterCensus a b bit bit = if bit then 343000 else 0 := by
  rw [← splitterCensus_eq]
  cases bit <;> simp

private theorem finisherCount_of_overlap (t : Nat) (ht : t ≤ 6) :
    29400 - (6 - t) * 4096 = 4824 + 4096 * t := by omega

/-- A first-finisher class needs only the total weight of its cut states.
The tag records half the first overlap, which is even for complementary
pairs of bad palettes. -/
theorem sum_firstFinisher_by_overlap_class {X Y : Type*} [Fintype X] [Fintype Y]
    (weight : X → Nat) (tag : X → Fin 4) (a b : X → Y → StandardBadSets)
    (ha : ∀ x y, (a x y).sixEach) (hb : ∀ x y, (b x y).sixEach)
    (hoverlap : ∀ x y, ((a x y).first ∩ (b x y).first).card = 2 * (tag x).val) :
    (∑ x : X, weight x * ∑ y : Y, (a x y).count (b x y) .firstFinisher) =
      ∑ t : Fin 4, (∑ x ∈ univ with tag x = t, weight x) *
        (Fintype.card Y * (4824 + 8192 * t.val)) := by
  calc
    _ = ∑ x : X, weight x * (Fintype.card Y * (4824 + 8192 * (tag x).val)) := by
      apply sum_congr rfl
      intro x _
      have ht : 2 * (tag x).val ≤ 6 := by have h := (tag x).isLt; omega
      have ht' : 4096 * (2 * (tag x).val) = 8192 * (tag x).val := by omega
      simp_rw [firstFinisher_count (a x _) (b x _) (ha x _) (hb x _), hoverlap,
        finisherCount_of_overlap _ ht, ht']
      simp
    _ = _ := by
      rw [← sum_fiberwise univ tag (fun x => weight x *
        (Fintype.card Y * (4824 + 8192 * (tag x).val)))]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]

/-- The relative first-finisher cost uses only the three positive classes.
The baseline is charged uniformly, including on the zero-overlap class. -/
theorem sum_firstOverlap_penalty {X : Type*} [Fintype X] (tag : X → Fin 4) :
    (∑ x : X, (4824 + 8192 * (tag x).val)) =
      4824 * Fintype.card X + 8192 *
        ((univ.filter (fun x => tag x = 1)).card +
          2 * (univ.filter (fun x => tag x = 2)).card +
          3 * (univ.filter (fun x => tag x = 3)).card) := by
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.mul_comm _ 4824]
  have h : (∑ x : X, (tag x).val) =
      ∑ t : Fin 4, (univ.filter (fun x => tag x = t)).card * t.val := by
    calc
      _ = ∑ t : Fin 4, ∑ x ∈ univ with tag x = t, t.val :=
        (sum_fiberwise' univ tag Fin.val).symm
      _ = _ := by simp
  rw [h, Fin.sum_univ_four]
  simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add]
  congr 1
  congr 1
  omega

/-- Count first-finisher failures after a prefix from just the three positive
overlap-class populations, measured on the original inputs. -/
theorem sum_firstFinisher_by_input_classes {R X Y : Type*} [Fintype R] [Fintype Y]
    (cut : R → X) (tag : X → Fin 4) (a b : X → Y → StandardBadSets)
    (ha : ∀ x y, (a x y).sixEach) (hb : ∀ x y, (b x y).sixEach)
    (hoverlap : ∀ x y, ((a x y).first ∩ (b x y).first).card = 2 * (tag x).val) :
    (∑ r : R, ∑ y : Y, (a (cut r) y).count (b (cut r) y) .firstFinisher) =
      Fintype.card Y * (4824 * Fintype.card R + 8192 *
        ((univ.filter (fun r => tag (cut r) = 1)).card +
          2 * (univ.filter (fun r => tag (cut r) = 2)).card +
          3 * (univ.filter (fun r => tag (cut r) = 3)).card)) := by
  have heq (x : X) (y : Y) :
      (a x y).count (b x y) .firstFinisher = 4824 + 8192 * (tag x).val := by
    rw [firstFinisher_count _ _ (ha x y) (hb x y), hoverlap]
    have h := (tag x).isLt
    omega
  simp_rw [heq, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum]
  exact congrArg (Fintype.card Y * ·) (sum_firstOverlap_penalty (tag ∘ cut))

/-- Simultaneous bad palettes for two fixed proposals depend on their
relative permutation. The choice of the first proposal as origin is free. -/
theorem jointBad_card_relative {T : Type*} [Fintype T] (bad : T → Bool)
    (a b : Equiv.Perm T) :
    (univ.filter fun x => bad (a x) && bad (b x)).card =
      (univ.filter fun x => bad x && bad (b (a.symm x))).card := by
  simp only [card_filter]
  exact Fintype.sum_equiv a _ _ fun x => by rw [a.symm_apply_apply]

/-- Swapping two fixed proposals sends their relative permutation to its
inverse and preserves the joint bad-palette count. -/
theorem jointBad_card_inv {T : Type*} [Fintype T] (bad : T → Bool) (p : Equiv.Perm T) :
    (univ.filter fun x => bad x && bad (p x)).card =
      (univ.filter fun x => bad x && bad (p.symm x)).card := by
  simp only [card_filter]
  exact Fintype.sum_equiv p _ _ fun x => by rw [p.symm_apply_apply, Bool.and_comm]

/-- The sum of a finisher's per-mask counts for a fixed pair can be computed
once per relative permutation, including its inverse. The two proposals
use different coordinates for the same test `bad`. -/
theorem sum_finisher_by_relative_permutation {Y P : Type*} [Fintype Y] [Fintype P] [DecidableEq P]
    (bad : Y × P → Bool) (a b : Equiv.Perm (Y × P))
    (left right : Y → Finset P)
    (hleft : ∀ y p, p ∈ left y ↔ bad (a (y, p)) = true)
    (hright : ∀ y p, p ∈ right y ↔ bad (b (y, p)) = true)
    (hsize : ∀ y, (left y).card ≤ 6) :
    (∑ y : Y, (29400 - (6 - (left y ∩ right y).card) * 4096)) =
      Fintype.card Y * 4824 + 4096 *
        (univ.filter fun x => bad x && bad (b (a.symm x))).card := by
  have h (y : Y) : (left y ∩ right y).card =
      (univ.filter fun p => bad (a (y, p)) && bad (b (y, p))).card := by
    congr 1
    ext p
    simp [hleft, hright, Bool.and_eq_true]
  have hc (y : Y) := finisherCount_of_overlap (left y ∩ right y).card
    ((card_le_card inter_subset_left).trans (hsize y))
  simp_rw [hc]
  rw [sum_add_distrib, ← mul_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  congr 1
  congr 1
  simp_rw [h, card_filter]
  have hall := jointBad_card_relative bad a b
  simp only [card_filter] at hall
  rw [Fintype.sum_prod_type] at hall
  exact hall

end Rubik.Cube.Slotnet61.Lookahead
