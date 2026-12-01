module

public import Rubik.Slotnet61ChoiceWords
public import Rubik.Slotnet61ColorSampling
public import Rubik.Slotnet61PhysicalRouting
import Mathlib.Tactic

/-! The first split depends only on its first eight marked wires. After it
routes, the second split sees a balanced binary mask on the other sixteen. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Network

def firstFlag (c : Color) : Bool := decide (c = 0 ∨ c = 1)
def secondFlag (c : Color) : Bool := decide (c = 2 ∨ c = 3)

private theorem firstFlag_target : pack (firstFlag ∘ orbitTarget) = 255#24 := by decide

def firstInput (q : BalancedColoring) : EightMask 24 :=
  ⟨pack (firstFlag ∘ q.val), by
    rw [q.property.cpop_pack firstFlag, firstFlag_target]
    decide⟩

noncomputable section

def firstSplitSwaps (x : EightMask 24) : List (Fin 24 × Fin 24) :=
  chosenSwaps split24 (split24ChoiceWord x)

def splitColoring (q : BalancedColoring) : BalancedColoring :=
  ⟨eval colorSwap (firstSplitSwaps (firstInput q)) q.val,
    q.property.trans ⟨_, colorSwap_word _ _⟩⟩

theorem firstFlag_splitColoring (q : BalancedColoring) :
    pack (firstFlag ∘ (splitColoring q).val) = 255#24 := by
  change pack (firstFlag ∘ eval colorSwap (firstSplitSwaps (firstInput q)) q.val) = _
  rw [packing_commutes]
  exact split24ChoiceWord_routes (firstInput q)

def leftColoring (q : BalancedColoring) : Fin 8 → Color :=
  (splitColoring q).val ∘ Fin.castAdd 16

def rightColoring (q : BalancedColoring) : Fin 16 → Color :=
  (splitColoring q).val ∘ Fin.natAdd 8

theorem splitColoring_reorders (q : BalancedColoring) :
    Reorders (pairTarget 0 1) (leftColoring q) ∧ Reorders tailTarget (rightColoring q) := by
  have hl (i : Fin 8) : firstFlag (pairTarget 0 1 i) = true := by
    fin_cases i <;> decide
  have hr (i : Fin 16) : firstFlag (tailTarget i) = false := by
    fin_cases i <;> decide
  have hp := (firstFlag_splitColoring q).trans firstFlag_target.symm
  have hf : firstFlag ∘ (splitColoring q).val = firstFlag ∘ orbitTarget := by
    funext i
    simpa only [getLsbD_pack] using
      congrArg (fun v : BitVec 24 => v.getLsbD i.val) hp
  exact (splitColoring q).property.restrict firstFlag hl hr hf

theorem rightColoring_reorders (q : BalancedColoring) : Reorders tailTarget (rightColoring q) :=
  (splitColoring_reorders q).2

private theorem secondFlag_tailTarget : pack (secondFlag ∘ tailTarget) = 255#16 := by decide

def secondInput (q : BalancedColoring) : EightMask 16 :=
  ⟨pack (secondFlag ∘ rightColoring q), by
    rw [(rightColoring_reorders q).cpop_pack secondFlag, secondFlag_tailTarget]
    decide⟩

def inputPair (q : BalancedColoring) : EightMask 24 × EightMask 16 := (firstInput q, secondInput q)

def fullMask : EightMask 24 := ⟨255#24, by decide⟩

private def tailMask (q : BalancedColoring) : BitVec 16 :=
  pack (secondFlag ∘ q.val ∘ Fin.natAdd 8)

def permuteColoring (p : Equiv.Perm (Fin 24)) : Equiv.Perm BalancedColoring where
  toFun q := ⟨q.val ∘ p, q.property.trans ⟨p, rfl⟩⟩
  invFun q := ⟨q.val ∘ p.symm, q.property.trans ⟨p.symm, rfl⟩⟩
  left_inv q := Subtype.ext (by funext i; simp)
  right_inv q := Subtype.ext (by funext i; simp)

def swapColoring (swaps : List (Fin 24 × Fin 24)) : Equiv.Perm BalancedColoring :=
  permuteColoring (wirePermutation swaps).symm

theorem swapColoring_val (swaps : List (Fin 24 × Fin 24)) (q : BalancedColoring) :
    (swapColoring swaps q).val = eval colorSwap swaps q.val :=
  (colorSwap_word swaps q.val).symm

private theorem firstInput_swapColoring (swaps : List (Fin 24 × Fin 24)) (q : BalancedColoring) :
    (firstInput (swapColoring swaps q)).val = eval bitSwap swaps (firstInput q).val := by
  change pack (firstFlag ∘ (swapColoring swaps q).val) = _
  rw [swapColoring_val, packing_commutes]
  rfl

theorem firstInput_iff_canonical (x : EightMask 24) (q : BalancedColoring) :
    firstInput q = x ↔ firstInput (swapColoring (firstSplitSwaps x) q) = fullMask := by
  have hroute := split24ChoiceWord_routes x
  change eval bitSwap (firstSplitSwaps x) x.val = fullMask.val at hroute
  constructor
  · intro he
    apply Subtype.ext
    rw [firstInput_swapColoring, he, hroute]
  · intro he
    apply Subtype.ext
    apply (eval bitSwap (firstSplitSwaps x)).injective
    rw [← firstInput_swapColoring, he, hroute]

theorem splitColoring_eq (q : BalancedColoring) (x : EightMask 24)
    (h : firstInput q = x) :
    splitColoring q = swapColoring (firstSplitSwaps x) q := by
  apply Subtype.ext
  rw [swapColoring_val]
  change eval colorSwap (firstSplitSwaps (firstInput q)) q.val = _
  rw [h]

set_option maxHeartbeats 1000000 in
private def paired_fiber_equiv (x : EightMask 24) (y : EightMask 16) :
    {q : BalancedColoring // inputPair q = (x, y)} ≃
      {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = y.val} := by
  refine Equiv.subtypeEquiv (swapColoring (firstSplitSwaps x)) ?_
  intro q
  have he (hx : firstInput q = x) :
      (secondInput q).val = tailMask (swapColoring (firstSplitSwaps x) q) := by
    exact congrArg tailMask (splitColoring_eq q x hx)
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    refine ⟨(firstInput_iff_canonical x q).mp hx, ?_⟩
    rw [← he hx]
    exact congrArg Subtype.val hy
  · rintro ⟨ha, hb⟩
    have hx := (firstInput_iff_canonical x q).mpr ha
    exact Prod.ext hx (Subtype.ext ((he hx).trans hb))

private def liftRightSwaps (swaps : List (Fin 16 × Fin 16)) : List (Fin 24 × Fin 24) :=
  swaps.map fun s => (s.1.natAdd 8, s.2.natAdd 8)

private theorem tailMask_rightSwaps (swaps : List (Fin 16 × Fin 16)) (q : BalancedColoring) :
    tailMask (swapColoring (liftRightSwaps swaps) q) = eval bitSwap swaps (tailMask q) := by
  unfold tailMask
  rw [swapColoring_val]
  have ha := congrArg (fun p : Equiv.Perm (Fin 24 → Color) => p q.val)
    (lift_right_word (n := 8) (C := Color) swaps).symm
  change eval colorSwap (liftRightSwaps swaps) q.val =
    onRight (n := 8) (eval colorSwap swaps) q.val at ha
  rw [ha]
  have hright :
      (onRight (n := 8) (eval (colorSwap (C := Color)) swaps) q.val) ∘ Fin.natAdd 8 =
        eval colorSwap swaps (q.val ∘ Fin.natAdd 8) := by
    funext i
    change Fin.addCases (motive := fun _ => Color) (q.val ∘ Fin.castAdd 16)
        (eval colorSwap swaps (q.val ∘ Fin.natAdd 8)) (i.natAdd 8) = _
    exact Fin.addCases_right i
  change pack (secondFlag ∘ ((onRight (n := 8) (eval colorSwap swaps) q.val) ∘ Fin.natAdd 8)) = _
  rw [hright, packing_commutes]

private theorem swap_right_fixed_first (s : Fin 16 × Fin 16) :
    bitSwap (s.1.natAdd 8, s.2.natAdd 8) fullMask.val = fullMask.val := by
  have hzero (i : Fin 16) : (255#24).getLsbD (i.natAdd 8).val = false := by
    change (255 : ℕ).testBit (i.natAdd 8).val = false
    apply Nat.testBit_lt_two_pow
    exact (show 255 < 2 ^ 8 by decide).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
  change swapBits (s.1.natAdd 8) (s.2.natAdd 8) 255#24 = 255#24
  simp only [swapBits, hzero, ite_true]

private theorem eval_right_fixed_first (swaps : List (Fin 16 × Fin 16)) :
    eval bitSwap (liftRightSwaps swaps) fullMask.val = fullMask.val := by
  induction swaps with
  | nil => rfl
  | cons s ss ih =>
    simp only [liftRightSwaps, List.map_cons, eval_cons, Equiv.Perm.mul_apply,
      swap_right_fixed_first]
    exact ih

private theorem canonical_after_rightSwaps (swaps : List (Fin 16 × Fin 16)) (q : BalancedColoring) :
    firstInput q = fullMask ↔ firstInput (swapColoring (liftRightSwaps swaps) q) = fullMask := by
  constructor
  · intro h
    apply Subtype.ext
    rw [firstInput_swapColoring, h, eval_right_fixed_first]
  · intro h
    apply Subtype.ext
    apply (eval bitSwap (liftRightSwaps swaps)).injective
    rw [← firstInput_swapColoring, h, eval_right_fixed_first]

private def rightPath (x y : EightMask 16) : List (Fin 16 × Fin 16) :=
  chosenSwaps split16 (split16ChoiceWord x) ++ (chosenSwaps split16 (split16ChoiceWord y)).reverse

private theorem rightPath_routes (x y : EightMask 16) :
    eval bitSwap (rightPath x y) x.val = y.val := by
  have hinv (s : Fin 16 × Fin 16) : bitSwap (id s) = (bitSwap s)⁻¹ := by
    apply Equiv.ext
    intro i
    rfl
  have hreverse (swaps : List (Fin 16 × Fin 16)) :
      eval bitSwap swaps.reverse = (eval bitSwap swaps)⁻¹ := by
    simpa [undo] using eval_undo bitSwap id hinv swaps
  rw [rightPath, eval_append, Equiv.Perm.mul_apply, split16ChoiceWord_routes, hreverse]
  change (eval bitSwap (chosenSwaps split16 (split16ChoiceWord y))).symm 255#16 = y.val
  rw [Equiv.symm_apply_eq]
  exact (split16ChoiceWord_routes y).symm

private def canonical_fiber_equiv (y z : EightMask 16) :
    {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = y.val} ≃
      {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = z.val} := by
  refine Equiv.subtypeEquiv (swapColoring (liftRightSwaps (rightPath y z))) ?_
  intro q
  rw [← canonical_after_rightSwaps, tailMask_rightSwaps]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    rw [h, rightPath_routes]
  · intro h
    apply (eval bitSwap (rightPath y z)).injective
    rwa [rightPath_routes]

/-- The two successive binary inputs have a uniform joint distribution
under uniform balanced colors. All pairs of masks have equally large fibers. -/
theorem inputPair_fibers_equal (x y : EightMask 24 × EightMask 16) :
    Nat.card {q : BalancedColoring // inputPair q = x} =
      Nat.card {q : BalancedColoring // inputPair q = y} := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  exact Nat.card_congr ((paired_fiber_equiv x₁ x₂).trans
    ((canonical_fiber_equiv x₂ y₂).trans (paired_fiber_equiv y₁ y₂).symm))

private theorem cancel_pair_left {a b c d e : ℕ} (h : a * (b * c) = d * c * e)
    (hc : c ≠ 0) : a * b = d * e := by
  rw [← Nat.mul_assoc, Nat.mul_right_comm d c e] at h
  exact mul_right_cancel₀ hc h

private theorem cancel_pair_right {a b c d e : ℕ} (h : a * (b * c) = b * d * e)
    (hb : b ≠ 0) : a * c = d * e := by
  rw [Nat.mul_comm b c, Nat.mul_comm b d] at h
  exact cancel_pair_left h hb

theorem firstInput_filter_card (test : EightMask 24 → Bool) :
    (Finset.univ.filter fun q : BalancedColoring => test (firstInput q)).card *
      Fintype.card (EightMask 24) =
    (Finset.univ.filter fun x : EightMask 24 => test x).card * Fintype.card BalancedColoring := by
  let ref : EightMask 24 × EightMask 16 := (fullMask, ⟨255#16, by decide⟩)
  have h := filter_card_of_equal_fibers inputPair ref (fun x => test x.1)
    (fun x => inputPair_fibers_equal x ref)
  have heq : (Finset.univ.filter fun x : EightMask 24 × EightMask 16 => test x.1) =
      (Finset.univ.filter fun x : EightMask 24 => test x).product (Finset.univ : Finset (EightMask 16)) := by
    ext x
    simp
  have hp : ((Finset.univ.filter fun x : EightMask 24 => test x).product
        (Finset.univ : Finset (EightMask 16))).card = _ := Finset.card_product _ _
  rw [heq, Fintype.card_prod, hp, Finset.card_univ] at h
  have hpos : Fintype.card (EightMask 16) ≠ 0 := by rw [eightMask_card]; decide
  exact cancel_pair_left h hpos

theorem secondInput_filter_card (test : EightMask 16 → Bool) :
    (Finset.univ.filter fun q : BalancedColoring => test (secondInput q)).card *
      Fintype.card (EightMask 16) =
    (Finset.univ.filter fun x : EightMask 16 => test x).card * Fintype.card BalancedColoring := by
  let ref : EightMask 24 × EightMask 16 := (fullMask, ⟨255#16, by decide⟩)
  have h := filter_card_of_equal_fibers inputPair ref (fun x => test x.2)
    (fun x => inputPair_fibers_equal x ref)
  have heq : (Finset.univ.filter fun x : EightMask 24 × EightMask 16 => test x.2) =
      (Finset.univ : Finset (EightMask 24)).product (Finset.univ.filter fun x : EightMask 16 => test x) := by
    ext x
    simp
  have hp : ((Finset.univ : Finset (EightMask 24)).product
        (Finset.univ.filter fun x : EightMask 16 => test x)).card = _ := Finset.card_product _ _
  rw [heq, Fintype.card_prod, hp, Finset.card_univ] at h
  have hpos : Fintype.card (EightMask 24) ≠ 0 := by rw [eightMask_card]; decide
  exact cancel_pair_right h hpos


private abbrev SplitColorings :=
  {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = 255#16}

private def secondSplitSwaps (x : EightMask 16) : List (Fin 16 × Fin 16) :=
  chosenSwaps split16 (split16ChoiceWord x)

private def secondFiberEquiv (y : EightMask 16) :
    {q : BalancedColoring // firstInput q = fullMask ∧ tailMask q = y.val} ≃ SplitColorings := by
  refine Equiv.subtypeEquiv (swapColoring (liftRightSwaps (secondSplitSwaps y))) ?_
  intro q
  rw [← canonical_after_rightSwaps, tailMask_rightSwaps]
  exact and_congr_right fun _ =>
    ⟨fun h => h ▸ split16ChoiceWord_routes y,
     fun h => (eval bitSwap (secondSplitSwaps y)).injective
      (h.trans (split16ChoiceWord_routes y).symm)⟩

private def normalizeColoring : BalancedColoring ≃
    (EightMask 24 × EightMask 16) × SplitColorings :=
  (Equiv.sigmaFiberEquiv inputPair).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun x =>
      (paired_fiber_equiv x.1 x.2).trans (secondFiberEquiv x.2))

/-- The coloring of the last sixteen wires after the two coarse splits. -/
def afterSecondSplit (q : BalancedColoring) : Fin 16 → Color :=
  eval colorSwap (chosenSwaps split16 (split16ChoiceWord (secondInput q))) (rightColoring q)

private theorem normalized_values (q : BalancedColoring) :
    ((normalizeColoring q).2.val).val = @Fin.addCases 8 16 (fun _ => Color) (leftColoring q) (afterSecondSplit q) := by
  change (swapColoring (liftRightSwaps (secondSplitSwaps (secondInput q)))
    (swapColoring (firstSplitSwaps (firstInput q)) q)).val = _
  rw [← splitColoring_eq q (firstInput q) rfl, swapColoring_val]
  exact congrArg (fun p : Equiv.Perm (Fin 24 → Color) => p (splitColoring q).val)
    (lift_right_word (n := 8) (C := Color) (secondSplitSwaps (secondInput q))).symm

theorem reorders_join {n m : ℕ} {a x : Fin n → Color} {b y : Fin m → Color}
    (hl : Reorders a x) (hr : Reorders b y) :
    Reorders (Fin.addCases a b) (Fin.addCases x y) := by
  obtain ⟨p, rfl⟩ := hl
  obtain ⟨s, rfl⟩ := hr
  let e : Equiv.Perm (Fin (n + m)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr p s).trans finSumFinEquiv)
  refine ⟨e, ?_⟩
  funext i
  refine Fin.addCases (motive := fun j =>
    Fin.addCases (motive := fun _ => Color) (a ∘ p) (b ∘ s) j =
      Fin.addCases (motive := fun _ => Color) a b (e j)) (fun j => ?_) (fun j => ?_) i
  · simp [e, Function.comp_def, finSumFinEquiv_symm_apply_castAdd]
  · simp [e, Function.comp_def, finSumFinEquiv_symm_apply_natAdd]

private theorem restrict_of_pack {n m : ℕ} {a : Fin n → Color} {b : Fin m → Color}
    {q : Fin (n + m) → Color} (h : Reorders (Fin.addCases a b) q)
    (flag : Color → Bool) (hl : ∀ i, flag (a i) = true) (hr : ∀ i, flag (b i) = false)
    (he : pack (flag ∘ q) = pack (flag ∘ Fin.addCases a b)) :
    Reorders a (q ∘ Fin.castAdd m) ∧ Reorders b (q ∘ Fin.natAdd n) := by
  apply h.restrict flag hl hr
  funext i
  simpa only [getLsbD_pack] using congrArg (fun v : BitVec (n + m) => v.getLsbD i.val) he

abbrev PairColoring (a b : Color) := {q : Fin 8 → Color // Reorders (pairTarget a b) q}

set_option maxHeartbeats 2000000 in
private def splitGroups : SplitColorings ≃
    PairColoring 0 1 × PairColoring 2 3 × PairColoring 4 5 where
  toFun q := by
    have hfirst := restrict_of_pack (n := 8) (m := 16) q.val.property firstFlag
      (show ∀ i : Fin 8, firstFlag (pairTarget 0 1 i) = true by decide)
      (show ∀ i : Fin 16, firstFlag (tailTarget i) = false by decide)
      ((congrArg Subtype.val q.property.1).trans firstFlag_target.symm)
    have hsecond := restrict_of_pack (n := 8) (m := 8) hfirst.2 secondFlag
      (show ∀ i : Fin 8, secondFlag (pairTarget 2 3 i) = true by decide)
      (show ∀ i : Fin 8, secondFlag (pairTarget 4 5 i) = false by decide)
      (q.property.2.trans secondFlag_tailTarget.symm)
    exact (⟨_, hfirst.1⟩, ⟨_, hsecond.1⟩, ⟨_, hsecond.2⟩)
  invFun p := by
    let rest : Fin 16 → Color := @Fin.addCases 8 8 (fun _ => Color) p.2.1.val p.2.2.val
    let coloring : Fin 24 → Color := @Fin.addCases 8 16 (fun _ => Color) p.1.val rest
    have hfirst (i : Fin 8) : firstFlag (p.1.val i) = true := by
      obtain ⟨s, hs⟩ := p.1.property
      rw [hs]
      exact (by decide : ∀ i : Fin 8, firstFlag (pairTarget 0 1 i) = true) (s i)
    have hrest : Reorders tailTarget rest := reorders_join p.2.1.property p.2.2.property
    have hright (i : Fin 16) : firstFlag (rest i) = false := by
      obtain ⟨s, hs⟩ := hrest
      rw [hs]
      exact (by decide : ∀ i : Fin 16, firstFlag (tailTarget i) = false) (s i)
    have hmid (i : Fin 8) : secondFlag (p.2.1.val i) = true := by
      obtain ⟨s, hs⟩ := p.2.1.property
      rw [hs]
      exact (by decide : ∀ i : Fin 8, secondFlag (pairTarget 2 3 i) = true) (s i)
    have hlast (i : Fin 8) : secondFlag (p.2.2.val i) = false := by
      obtain ⟨s, hs⟩ := p.2.2.property
      rw [hs]
      exact (by decide : ∀ i : Fin 8, secondFlag (pairTarget 4 5 i) = false) (s i)
    refine ⟨⟨coloring, reorders_join p.1.property hrest⟩, ?_, ?_⟩
    · apply Subtype.ext
      exact (pack_partition _ _ firstFlag hfirst hright).trans (by decide)
    · change pack (secondFlag ∘ (coloring ∘ (Fin.natAdd 8 : Fin 16 → Fin 24))) = 255#16
      have htail : coloring ∘ (Fin.natAdd 8 : Fin 16 → Fin 24) = rest := by
        funext i
        exact @Fin.addCases_right 8 16 (fun _ => Color) p.1.val rest i
      rw [htail]
      exact (pack_partition _ _ secondFlag hmid hlast).trans (by decide)
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    let f := q.val.val
    have he : Fin.addCases (motive := fun _ => Color)
        (fun j : Fin 8 => f ((j.castAdd 8).natAdd 8))
        (fun j : Fin 8 => f ((j.natAdd 8).natAdd 8)) = (fun j : Fin 16 => f (j.natAdd 8)) := by
      funext i
      exact @Fin.addCases_castAdd_natAdd 8 8 (fun _ => Color) (fun j => f (j.natAdd 8)) i
    funext i
    change (@Fin.addCases 8 16 (fun _ => Color) (fun j => f (j.castAdd 16))
      (@Fin.addCases 8 8 (fun _ => Color)
        (fun j => f ((j.castAdd 8).natAdd 8))
        (fun j => f ((j.natAdd 8).natAdd 8)))) i = f i
    rw [he]
    exact @Fin.addCases_castAdd_natAdd 8 16 (fun _ => Color) f i
  right_inv p := by
    let tail := @Fin.addCases 8 8 (fun _ => Color) p.2.1.val p.2.2.val
    let f := @Fin.addCases 8 16 (fun _ => Color) p.1.val tail
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change f (i.castAdd 16) = p.1.val i
      exact Fin.addCases_left i
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        change f ((i.castAdd 8).natAdd 8) = p.2.1.val i
        rw [show f ((i.castAdd 8).natAdd 8) = tail (i.castAdd 8) from Fin.addCases_right _]
        exact Fin.addCases_left i
      · apply Subtype.ext
        funext i
        change f ((i.natAdd 8).natAdd 8) = p.2.2.val i
        rw [show f ((i.natAdd 8).natAdd 8) = tail (i.natAdd 8) from Fin.addCases_right _]
        exact Fin.addCases_right i

private def finisherColorings : BalancedColoring ≃
    (EightMask 24 × EightMask 16) ×
      (PairColoring 0 1 × PairColoring 2 3 × PairColoring 4 5) :=
  normalizeColoring.trans ((Equiv.refl _).prodCongr splitGroups)

theorem second_split_reorders (q : BalancedColoring) :
    Reorders (pairTarget 2 3) (afterSecondSplit q ∘ Fin.castAdd 8) ∧
      Reorders (pairTarget 4 5) (afterSecondSplit q ∘ Fin.natAdd 8) := by
  let swaps := chosenSwaps split16 (split16ChoiceWord (secondInput q))
  have hs : Reorders tailTarget (afterSecondSplit q) :=
    (rightColoring_reorders q).trans ⟨_, colorSwap_word swaps _⟩
  have hp : pack (secondFlag ∘ afterSecondSplit q) = 255#16 := by
    change pack (secondFlag ∘ eval colorSwap swaps (rightColoring q)) = _
    rw [packing_commutes]
    exact split16ChoiceWord_routes (secondInput q)
  have htarget : pack (secondFlag ∘ tailTarget) = 255#16 := by decide
  have hf : secondFlag ∘ afterSecondSplit q = secondFlag ∘ tailTarget := by
    funext i
    simpa only [getLsbD_pack] using
      congrArg (fun x : BitVec 16 => x.getLsbD i.val) (hp.trans htarget.symm)
  have hl (i : Fin 8) : secondFlag (pairTarget 2 3 i) = true := by fin_cases i <;> decide
  have hr (i : Fin 8) : secondFlag (pairTarget 4 5 i) = false := by fin_cases i <;> decide
  exact hs.restrict secondFlag hl hr hf

def firstFinisherInput (q : BalancedColoring) : PairColoring 0 1 :=
  ⟨leftColoring q, (splitColoring_reorders q).1⟩

def secondFinisherInput (q : BalancedColoring) : PairColoring 2 3 :=
  ⟨afterSecondSplit q ∘ Fin.castAdd 8, (second_split_reorders q).1⟩

def thirdFinisherInput (q : BalancedColoring) : PairColoring 4 5 :=
  ⟨afterSecondSplit q ∘ Fin.natAdd 8, (second_split_reorders q).2⟩

private theorem finisherColorings_values (q : BalancedColoring) :
    (finisherColorings q).2 = (firstFinisherInput q, secondFinisherInput q, thirdFinisherInput q) := by
  have h := normalized_values q
  unfold finisherColorings
  change splitGroups (normalizeColoring q).2 = _
  apply Prod.ext
  · apply Subtype.ext
    change ((normalizeColoring q).2.val).val ∘ (Fin.castAdd 16 : Fin 8 → Fin 24) = _
    rw [h]
    funext i
    exact Fin.addCases_left i
  · apply Prod.ext
    · apply Subtype.ext
      change ((normalizeColoring q).2.val).val ∘ (Fin.natAdd 8 : Fin 16 → Fin 24) ∘
        (Fin.castAdd 8 : Fin 8 → Fin 16) = _
      rw [h]
      funext i
      exact Fin.addCases_right (i.castAdd 8)
    · apply Subtype.ext
      change ((normalizeColoring q).2.val).val ∘ (Fin.natAdd 8 : Fin 16 → Fin 24) ∘
        (Fin.natAdd 8 : Fin 8 → Fin 16) = _
      rw [h]
      funext i
      exact Fin.addCases_right (i.natAdd 8)

open TwoOptionNetwork

private theorem pairTarget_colors (a b : Color) (i : Fin 8) :
    pairTarget a b i = a ∨ pairTarget a b i = b := by
  fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem pairFlag_target {a b : Color} (hab : a ≠ b) :
    pack ((fun c : Color => decide (c = a)) ∘ pairTarget a b) = 15#8 :=
  (pack_partition _ _ (fun c : Color => decide (c = a))
    (fun _ : Fin 4 => by simp) (fun _ : Fin 4 => by simp [hab.symm])).trans (by decide)

private theorem pairFlag_inj {a b : Color} {q r : Fin 8 → Color}
    (hq : Reorders (pairTarget a b) q) (hr : Reorders (pairTarget a b) r)
    (h : pack ((fun c : Color => decide (c = a)) ∘ q) =
      pack ((fun c : Color => decide (c = a)) ∘ r)) : q = r := by
  obtain ⟨p, rfl⟩ := hq
  obtain ⟨s, rfl⟩ := hr
  funext i
  have hi := congrArg (fun x : BitVec 8 => x.getLsbD i.val) h
  simp only [getLsbD_pack, Function.comp_apply] at hi
  rcases pairTarget_colors a b (p i) with h₁ | h₁ <;>
    rcases pairTarget_colors a b (s i) with h₂ | h₂ <;>
    simp_all [Function.comp_def]

/-- The four positions occupied by the first color in an eight-wire group. -/
def pairMask {a b : Color} (hab : a ≠ b) (q : PairColoring a b) : FourMask :=
  ⟨pack ((fun c : Color => decide (c = a)) ∘ q.val),
    (q.property.cpop_pack _).trans (by rw [pairFlag_target hab]; decide)⟩

private theorem pairMask_surjective {a b : Color} (hab : a ≠ b) :
    Function.Surjective (pairMask hab) := by
  intro x
  let ts := finish 0
  let swaps := chosenSwaps ts (greedyWord 15#8 ts x.val)
  let q := (eval (colorSwap (C := Color)) swaps).symm (pairTarget a b)
  have hq : Reorders (pairTarget a b) q := by
    refine ⟨wirePermutation swaps, ?_⟩
    apply (eval colorSwap swaps).injective
    rw [Equiv.apply_symm_apply, colorSwap_word]
    funext i
    simp
  refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
  apply (eval bitSwap swaps).injective
  change eval bitSwap swaps (pack ((fun c : Color => decide (c = a)) ∘ q)) = _
  rw [← packing_commutes, Equiv.apply_symm_apply, pairFlag_target hab]
  exact (greedyWord_routes _ _ _ (routes_of_binaryReachable_eq (finishChecked 0) x.property)).symm

private def pairMaskEquiv {a b : Color} (hab : a ≠ b) : PairColoring a b ≃ FourMask :=
  Equiv.ofBijective (pairMask hab)
    ⟨fun q r h => Subtype.ext (pairFlag_inj q.property r.property (congrArg Subtype.val h)),
      pairMask_surjective hab⟩

theorem pairColoring_card {a b : Color} (hab : a ≠ b) [Fintype (PairColoring a b)] :
    Fintype.card (PairColoring a b) = 70 :=
  (Fintype.card_congr (pairMaskEquiv hab)).trans (weightMask_card 8 4)

private def finisherMasks : BalancedColoring ≃
    (EightMask 24 × EightMask 16) × (FourMask × FourMask × FourMask) :=
  finisherColorings.trans ((Equiv.refl _).prodCongr
    ((pairMaskEquiv (a := 0) (b := 1) (by decide)).prodCongr
      ((pairMaskEquiv (a := 2) (b := 3) (by decide)).prodCongr
        (pairMaskEquiv (a := 4) (b := 5) (by decide)))))

/-- A finisher sees a uniform four-of-eight mask after the coarse splits. -/
def finisherInput (i : Fin 3) (q : BalancedColoring) : FourMask :=
  if i = 0 then pairMask (by decide) (firstFinisherInput q)
  else if i = 1 then pairMask (by decide) (secondFinisherInput q)
  else pairMask (by decide) (thirdFinisherInput q)

private theorem finisherMasks_values (q : BalancedColoring) :
    (finisherMasks q).2 = (finisherInput 0 q, finisherInput 1 q, finisherInput 2 q) := by
  change (pairMask (by decide) (finisherColorings q).2.1,
    pairMask (by decide) (finisherColorings q).2.2.1,
    pairMask (by decide) (finisherColorings q).2.2.2) = _
  rw [finisherColorings_values]
  rfl

theorem filter_first_card {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) (test : B → Bool) :
    (Finset.univ.filter fun q : A => test (e q).1).card * Fintype.card B =
      (Finset.univ.filter fun x : B => test x).card * Fintype.card A := by
  have h := filter_card_equiv e (fun x => test x.1)
  have hp : (Finset.univ.filter fun x : B × C => test x.1) =
      (Finset.univ.filter fun b => test b).product (Finset.univ : Finset C) := by
    ext x
    simp
  have hcard : ((Finset.univ.filter fun b : B => test b).product (Finset.univ : Finset C)).card =
      (Finset.univ.filter fun b : B => test b).card * Fintype.card C := by
    simpa only [Finset.product_eq_sprod, Finset.card_univ] using
      (Finset.card_product (Finset.univ.filter fun b : B => test b) (Finset.univ : Finset C))
  rw [hp, hcard] at h
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  rw [h, hc]
  ac_rfl

theorem finisherInput_filter_card (i : Fin 3) (test : FourMask → Bool) :
    (Finset.univ.filter fun q : BalancedColoring => test (finisherInput i q)).card *
      Fintype.card FourMask =
    (Finset.univ.filter fun x : FourMask => test x).card * Fintype.card BalancedColoring := by
  let A := EightMask 24 × EightMask 16
  let B := FourMask
  fin_cases i
  · let e := finisherMasks.trans ((Equiv.prodComm A (B × B × B)).trans (Equiv.prodAssoc B (B × B) A))
    exact (by
      convert filter_first_card e test using 3
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change test (finisherInput 0 q) = true ↔ test (finisherMasks q).2.1 = true
      rw [finisherMasks_values])
  · let e := finisherMasks.trans ((Equiv.prodComm A (B × B × B)).trans
      ((Equiv.prodAssoc B (B × B) A).trans
        ((Equiv.prodComm B ((B × B) × A)).trans
          ((Equiv.prodAssoc (B × B) A B).trans (Equiv.prodAssoc B B (A × B))))))
    exact (by
      convert filter_first_card e test using 3
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change test (finisherInput 1 q) = true ↔ test (finisherMasks q).2.2.1 = true
      rw [finisherMasks_values])
  · let e := finisherMasks.trans ((Equiv.prodComm A (B × B × B)).trans
      ((Equiv.prodAssoc B (B × B) A).trans
        ((Equiv.prodComm B ((B × B) × A)).trans
          ((Equiv.prodAssoc (B × B) A B).trans
            (((Equiv.prodComm B B).prodCongr (Equiv.refl (A × B))).trans
              (Equiv.prodAssoc B B (A × B)))))))
    exact (by
      convert filter_first_card e test using 3
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change test (finisherInput 2 q) = true ↔ test (finisherMasks q).2.2.2 = true
      rw [finisherMasks_values])

/-- Use the greedy binary route for the two colors of one finisher. -/
def finisherWord (g : Fin 3) (x : FourMask) : List Bool :=
  greedyWord 15#8 (finish g) x.val

theorem finisherWord_length (g : Fin 3) (x : FourMask) :
    (finisherWord g x).length = (colorStages (finish g)).length := by
  simpa only [finisherWord, colorStages, List.length_map] using greedyWord_length 15#8 (finish g) x.val

theorem finisherWord_first (g : Fin 3) (x : FourMask) :
    (finisherWord g x)[0]? = some ((finisherOn g).testBit x.val.toNat) := by
  have hparts : finish g = (finish g)[0]! :: (finish g).drop 1 := by fin_cases g <;> rfl
  have h := routes_of_binaryReachable_eq (finishChecked g) x.property
  rw [hparts] at h
  unfold finisherWord
  nth_rw 1 [hparts]
  rw [greedyWord_first]
  exact congrArg some (forcedMask_bit _ _ _ _ h).symm

theorem sort_pair_of_mask {a b : Color} (hab : a ≠ b) (q : PairColoring a b)
    (swaps : List (Fin 8 × Fin 8)) (h : eval bitSwap swaps (pairMask hab q).val = 15#8) :
    eval colorSwap swaps q.val = pairTarget a b := by
  apply pairFlag_inj (r := pairTarget a b) (q.property.trans ⟨_, colorSwap_word swaps _⟩) ⟨Equiv.refl _, rfl⟩
  rw [packing_commutes, pairFlag_target hab]
  exact h

theorem finisherWord_routes (g : Fin 3) {a b : Color} (hab : a ≠ b) (q : PairColoring a b) :
    eval colorSwap (chosenSwaps (finish g) (finisherWord g (pairMask hab q))) q.val =
      pairTarget a b :=
  sort_pair_of_mask hab q _ (greedyWord_routes 15#8 (finish g) (pairMask hab q).val
    (routes_of_binaryReachable_eq (finishChecked g) (pairMask hab q).property))

end

end Rubik.Cube.Slotnet61
