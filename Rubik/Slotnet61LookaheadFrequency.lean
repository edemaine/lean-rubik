module

public import Rubik.Slotnet61LookaheadCoordinates
public import Rubik.Slotnet61LookaheadBudget
import Mathlib.Tactic

/-! Count the first 31 stage bits on the first split's coordinates and
the last 30 bits on the second split's coordinates. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Network

noncomputable instance {a b : Color} : Fintype (PairColoring a b) := Fintype.ofFinite _
noncomputable instance : Fintype RightColoring := Fintype.ofFinite _

theorem firstCoordinates_card : Fintype.card FirstCoordinates = 51482970 := by
  rw [Fintype.card_prod, eightMask_card, pairColoring_card (by decide : (0 : Color) ≠ 1)]
  decide

theorem secondCoordinates_card : Fintype.card SecondCoordinates = 63063000 := by
  rw [Fintype.card_prod, Fintype.card_prod, eightMask_card,
    pairColoring_card (by decide : (2 : Color) ≠ 3),
    pairColoring_card (by decide : (4 : Color) ≠ 5)]
  decide

noncomputable def firstLocalEvent (i : Fin 61) (a : FirstCoordinates) : Bool :=
  rareChoice i ((firstLocalWord a)[i.val]?.getD false)

noncomputable def secondLocalEvent (i : Fin 61) (a : SecondCoordinates) : Bool :=
  rareChoice i ((secondLocalWord a)[i.val - 31]?.getD false)

theorem rareEvent_first (i : Fin 61) (hi : i.val < 31) (q : BalancedColoring) :
    rareEvent weightedPolicy i q = firstLocalEvent i (referenceFirst q).1 := by
  simp only [rareEvent, bitAt, refinedStageNumber_refinedStageAt, weightedPolicy, firstLocalEvent, routeWord_append]
  rw [List.getElem?_append_left (hi.trans_eq (firstWord_length q).symm),
    firstWord_coordinates q _ rfl]

theorem rareEvent_second (i : Fin 61) (hi : 31 ≤ i.val) (q : BalancedColoring) :
    rareEvent weightedPolicy i q = secondLocalEvent i (referenceSecond (rightInput q)) := by
  simp only [rareEvent, bitAt, refinedStageNumber_refinedStageAt, weightedPolicy, secondLocalEvent, routeWord_append,
    List.getElem?_append_right ((firstWord_length q).trans_le hi), firstWord_length,
    secondWord_coordinates]

theorem firstEvent_card_mul (i : Fin 61) (hi : i.val < 31) :
    (univ.filter fun q : BalancedColoring => rareEvent weightedPolicy i q).card * 51482970 =
      (univ.filter fun a : FirstCoordinates => firstLocalEvent i a).card *
        Fintype.card BalancedColoring := by
  rw [← firstCoordinates_card]
  simpa only [← rareEvent_first i hi] using filter_first_card referenceFirst (firstLocalEvent i)

theorem secondEvent_card_mul (i : Fin 61) (hi : 31 ≤ i.val) :
    (univ.filter fun q : BalancedColoring => rareEvent weightedPolicy i q).card * 63063000 =
      (univ.filter fun a : SecondCoordinates => secondLocalEvent i a).card *
        Fintype.card BalancedColoring := by
  let e := lookaheadCoordinates.trans ((Equiv.prodComm FirstCoordinates RightColoring).trans
    (referenceSecond.prodCongr (Equiv.refl FirstCoordinates)))
  have h (q : BalancedColoring) : (e q).1 = referenceSecond (rightInput q) :=
    congrArg referenceSecond (lookaheadCoordinates_right q)
  rw [← secondCoordinates_card]
  simpa only [h, ← rareEvent_second i hi] using filter_first_card e (secondLocalEvent i)

/-- The local finite counts suffice even though the second split runs after
the first split's color-dependent choice. -/
theorem rates_of_local_counts
    (hfirst : ∀ i : Fin 61, i.val < 31 → (parameters i).limit < (parameters i).width →
      (univ.filter fun a : FirstCoordinates => firstLocalEvent i a).card ≤ (parameters i).numerator)
    (hsecond : ∀ i : Fin 61, 31 ≤ i.val → (parameters i).limit < (parameters i).width →
      (univ.filter fun a : SecondCoordinates => secondLocalEvent i a).card ≤ (parameters i).numerator) :
    CertifiedRates weightedPolicy := by
  intro i hs
  have arith {d : ℕ} (hd : (parameters i).denominator = d)
      (c : ℕ)
      (hc : c ≤ (parameters i).numerator)
      (h : (univ.filter fun a : BalancedColoring => rareEvent weightedPolicy i a).card * d =
        c * Fintype.card BalancedColoring) :
      ((univ.filter fun a : BalancedColoring => rareEvent weightedPolicy i a).card : ℝ) ≤
        rate i * Fintype.card BalancedColoring := by
    have hpos : (0 : ℝ) < d := by
      exact_mod_cast (hd ▸ denominator_positive i)
    have hreal : ((univ.filter fun a : BalancedColoring => rareEvent weightedPolicy i a).card : ℝ) * d =
        (c : ℝ) * Fintype.card BalancedColoring := by exact_mod_cast h
    unfold rate
    rw [hd, div_mul_eq_mul_div]
    apply (le_div_iff₀ hpos).mpr
    rw [hreal]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)
  by_cases hi : i.val < 31
  · have hd : (parameters i).denominator = 51482970 :=
      (by decide : ∀ j : Fin 61, j.val < 31 → (parameters j).limit < (parameters j).width →
        (parameters j).denominator = 51482970) i hi hs
    exact arith hd _ (hfirst i hi hs) (firstEvent_card_mul i hi)
  · have hi' := Nat.le_of_not_gt hi
    have hd : (parameters i).denominator = 63063000 :=
      (by decide : ∀ j : Fin 61, 31 ≤ j.val → (parameters j).limit < (parameters j).width →
        (parameters j).denominator = 63063000) i hi' hs
    exact arith hd _ (hsecond i hi' hs) (secondEvent_card_mul i hi')

end Rubik.Cube.Slotnet61.Lookahead
