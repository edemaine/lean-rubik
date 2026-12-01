module

public import Rubik.Slotnet61LookaheadPolicy
import Mathlib.Tactic

/-! Factor a balanced coloring into its coarse mask and the colorings
within the two groups. Changing the first route permutes the second
group by a permutation determined only by the first group's data. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

theorem flag_of_group {n m : ℕ} {a : Fin n → Color} {b : Fin m → Color}
    (flag : Color → Bool) (hl : ∀ i, flag (a i) = true) (hr : ∀ i, flag (b i) = false)
    (i : Fin (n + m)) : flag (Fin.addCases a b i) = decide (i.val < n) := by
  refine Fin.addCases (motive := fun i => flag (Fin.addCases a b i) = decide (i.val < n))
    (fun i => ?_) (fun i => ?_) i
  · simp [hl, i.isLt]
  · simp [Fin.addCases_right, hr]

theorem pack_inj {n : ℕ} {a b : Fin n → Bool} (h : pack a = pack b) : a = b := by
  funext i
  simpa only [getLsbD_pack] using congrArg (fun x : BitVec n => x.getLsbD i.val) h

/-- The colorings in a fixed split fiber are a product of the two group colorings. -/
def splitFiber {n m : ℕ} (a : Fin n → Color) (b : Fin m → Color) (flag : Color → Bool)
    (hl : ∀ i, flag (a i) = true) (hr : ∀ i, flag (b i) = false) :
    {q : {q : Fin (n + m) → Color // Reorders (Fin.addCases a b) q} //
      pack (flag ∘ q.val) = pack (flag ∘ Fin.addCases a b)} ≃
      {q : Fin n → Color // Reorders a q} × {q : Fin m → Color // Reorders b q} where
  toFun q :=
    let h := q.val.property.restrict flag hl hr (pack_inj q.property)
    (⟨q.val.val ∘ Fin.castAdd m, h.1⟩, ⟨q.val.val ∘ Fin.natAdd n, h.2⟩)
  invFun p :=
    ⟨⟨@Fin.addCases n m (fun _ => Color) p.1.val p.2.val,
      reorders_join p.1.property p.2.property⟩, by
      apply congrArg pack
      obtain ⟨l, hleft⟩ := p.1.property
      obtain ⟨r, hright⟩ := p.2.property
      have hL (i : Fin n) : flag (p.1.val i) = true := by rw [hleft]; exact hl (l i)
      have hR (i : Fin m) : flag (p.2.val i) = false := by rw [hright]; exact hr (r i)
      funext i
      exact (flag_of_group flag hL hR i).trans (flag_of_group flag hl hr i).symm⟩
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact @Fin.addCases_castAdd_natAdd n m (fun _ => Color) q.val.val i
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · exact @Fin.addCases_left n m (fun _ => Color) p.1.val p.2.val i
    · exact @Fin.addCases_right n m (fun _ => Color) p.1.val p.2.val i

theorem firstLeftFlag (i : Fin 8) : firstFlag (pairTarget 0 1 i) = true := by
  fin_cases i <;> decide
theorem firstRightFlag (i : Fin 16) : firstFlag (tailTarget i) = false := by
  fin_cases i <;> decide

theorem secondLeftFlag (i : Fin 8) : secondFlag (pairTarget 2 3 i) = true := by
  fin_cases i <;> decide
theorem secondRightFlag (i : Fin 8) : secondFlag (pairTarget 4 5 i) = false := by
  fin_cases i <;> decide

abbrev FirstCoordinates := EightMask 24 × PairColoring 0 1
abbrev SecondCoordinates := EightMask 16 × (PairColoring 2 3 × PairColoring 4 5)

noncomputable def referenceFirst : BalancedColoring ≃ FirstCoordinates × RightColoring :=
  ((Equiv.sigmaFiberEquiv firstInput).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun x =>
      (Equiv.subtypeEquiv (swapColoring (firstSplitSwaps x)) fun q => by
        change firstInput q = x ↔ pack (firstFlag ∘ (swapColoring (firstSplitSwaps x) q).val) =
          pack (firstFlag ∘ orbitTarget)
        rw [firstInput_iff_canonical, Subtype.ext_iff]
        rfl).trans (splitFiber _ _ firstFlag firstLeftFlag firstRightFlag))).trans
    (Equiv.prodAssoc _ _ _).symm

theorem referenceFirst_mask (q : BalancedColoring) : (referenceFirst q).1.1 = firstInput q := rfl

theorem referenceFirst_left (q : BalancedColoring) : (referenceFirst q).1.2.val = leftColoring q := by
  change (swapColoring (firstSplitSwaps (firstInput q)) q).val ∘ Fin.castAdd 16 = _
  rw [← splitColoring_eq q _ rfl]
  rfl

theorem referenceFirst_right (q : BalancedColoring) : (referenceFirst q).2.val = rightColoring q := by
  change (swapColoring (firstSplitSwaps (firstInput q)) q).val ∘ (Fin.natAdd 8 : Fin 16 → Fin 24) = _
  rw [← splitColoring_eq q _ rfl]
  rfl

def secondReference (x : EightMask 16) : Route split16 x.val 255#16 :=
  ⟨split16ChoiceWord x, split16ChoiceWord_length x, split16ChoiceWord_routes x⟩

def permuteRight (p : Equiv.Perm (Fin 16)) : Equiv.Perm RightColoring where
  toFun q := ⟨q.val ∘ p, q.property.trans ⟨p, rfl⟩⟩
  invFun q := ⟨q.val ∘ p.symm, q.property.trans ⟨p.symm, rfl⟩⟩
  left_inv q := Subtype.ext (by funext i; simp)
  right_inv q := Subtype.ext (by funext i; simp)

noncomputable def referenceSecond : RightColoring ≃ SecondCoordinates :=
  (Equiv.sigmaFiberEquiv secondMask).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun x =>
      (Equiv.subtypeEquiv
        (permuteRight (wirePermutation (chosenSwaps split16 (secondReference x).word)).symm)
        fun q => by
          let swaps := chosenSwaps split16 (secondReference x).word
          change secondMask q = x ↔
            pack (secondFlag ∘ (q.val ∘ (wirePermutation swaps).symm)) = pack (secondFlag ∘ tailTarget)
          rw [← colorSwap_word, packing_commutes, show pack (secondFlag ∘ tailTarget) = 255#16 by decide,
            ← (secondReference x).routes]
          exact Subtype.ext_iff.trans (eval bitSwap swaps).injective.eq_iff.symm).trans
        (splitFiber _ _ secondFlag secondLeftFlag secondRightFlag))

theorem referenceSecond_mask (q : RightColoring) : (referenceSecond q).1 = secondMask q := rfl

/-- A relative wire permutation that preserves the split restricts to
permutations independent of the colors inside either group. -/
theorem restrictWirePermutation {n m : ℕ} (p : Equiv.Perm (Fin (n + m)))
    (hp : ∀ i, ((p i).val < n) ↔ i.val < n) :
    ∃ l : Equiv.Perm (Fin n), ∃ r : Equiv.Perm (Fin m),
      (∀ i, p (i.castAdd m) = (l i).castAdd m) ∧
      ∀ i, p (i.natAdd n) = (r i).natAdd n := by
  let flag (i : Fin (n + m)) : Bool := decide (i.val < n)
  have he : Fin.addCases (Fin.castAdd m) (Fin.natAdd n) = @id (Fin (n + m)) :=
    (groups n m (Fin (n + m))).left_inv id
  have hq : Reorders (Fin.addCases (Fin.castAdd m) (Fin.natAdd n)) p := by
    exact ⟨p, by rw [he]; rfl⟩
  have hf : flag ∘ p = flag ∘ Fin.addCases (Fin.castAdd m) (Fin.natAdd n) := by
    rw [he]
    funext i
    simp only [Function.comp_apply, id_eq, flag]
    by_cases hi : i.val < n
    · simp [hi, (hp i).mpr hi]
    · simp [hi, (not_congr (hp i)).mpr hi]
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hq.restrict flag
    (fun i => decide_eq_true i.isLt) (fun i => decide_eq_false (by simp)) hf
  exact ⟨l, r, congrFun hl, congrFun hr⟩

theorem relativeFirstRoutes (x : EightMask 24) (r : Route split24 x.val 255#24) :
    ∃ l : Equiv.Perm (Fin 8), ∃ t : Equiv.Perm (Fin 16),
      ∀ (q : BalancedColoring) (h : firstInput q = x),
        firstLeft q (h.symm ▸ r) = leftColoring q ∘ l ∧
        firstRight q (h.symm ▸ r) = rightColoring q ∘ t := by
  let old := wirePermutation (firstSplitSwaps x)
  let new := wirePermutation (chosenSwaps split24 r.word)
  let p := new.symm.trans old
  have hpre (q : BalancedColoring) (h : firstInput q = x) :
      (h.symm ▸ r : Route split24 (firstInput q).val 255#24).applyColors q.val =
        (splitColoring q).val ∘ p := by
    change eval colorSwap (chosenSwaps split24 (h.symm ▸ r : Route split24
      (firstInput q).val 255#24).word) q.val = _
    rw [splitColoring_eq q x h, swapColoring_val, colorSwap_word, colorSwap_word]
    have hw : (h.symm ▸ r : Route split24 (firstInput q).val 255#24).word = r.word := by
      subst x
      rfl
    rw [hw]
    funext i
    change q.val (new.symm i) = q.val (old.symm (old (new.symm i)))
    rw [Equiv.symm_apply_apply]
  let q₀ := referenceFirst.symm ((x, ⟨pairTarget 0 1, ⟨Equiv.refl _, rfl⟩⟩),
    ⟨tailTarget, ⟨Equiv.refl _, rfl⟩⟩)
  have hx : firstInput q₀ = x := by
    rw [← referenceFirst_mask, Equiv.apply_symm_apply]
  let f : Fin 24 → Bool := fun i => decide (i.val < 8)
  have hf : pack f = 255#24 := by decide
  have hbefore : firstFlag ∘ (splitColoring q₀).val = f :=
    pack_inj ((firstFlag_splitColoring q₀).trans hf.symm)
  have hafter := (hx.symm ▸ r : Route split24 (firstInput q₀).val 255#24).pack_applyColors
    firstFlag q₀.val rfl
  have he := pack_inj (hafter.trans hf.symm)
  rw [hpre q₀ hx, ← Function.comp_assoc, hbefore] at he
  have hp (i : Fin 24) : ((p i).val < 8) ↔ i.val < 8 := by
    simpa [f, Function.comp_def] using congrFun he i
  obtain ⟨l, t, hl, ht⟩ := restrictWirePermutation (n := 8) (m := 16) p hp
  refine ⟨l, t, fun q h => ⟨?_, ?_⟩⟩ <;> funext i
  · simp only [firstLeft, hpre q h, leftColoring, Function.comp_apply, hl]
  · simp only [firstRight, hpre q h, rightColoring, Function.comp_apply, ht]

set_option maxHeartbeats 1000000 in
theorem firstRouteAt_eq {x : EightMask 24} {q q' : BalancedColoring}
    (h : firstInput q = x) (h' : firstInput q' = x) (hl : leftColoring q = leftColoring q') :
    firstRouteAt x q h = firstRouteAt x q' h' := by
  have hword :
      (fun r : Route split24 x.val 255#24 => finishFirstAfter q (h.symm ▸ r)) =
        fun r : Route split24 x.val 255#24 => finishFirstAfter q' (h'.symm ▸ r) := by
    funext r
    obtain ⟨l, _, hrel⟩ := relativeFirstRoutes x r
    have he : firstLeft q (h.symm ▸ r) = firstLeft q' (h'.symm ▸ r) := by
      rw [(hrel q h).1, (hrel q' h').1, hl]
    have hm : (⟨firstLeft q (h.symm ▸ r), (firstSplit_reorders q (h.symm ▸ r)).1⟩ :
        PairColoring 0 1) = ⟨firstLeft q' (h'.symm ▸ r), (firstSplit_reorders q' (h'.symm ▸ r)).1⟩ :=
      Subtype.ext he
    unfold finishFirstAfter
    rw [hm]
  unfold firstRouteAt
  exact congrArg (fun f : Route split24 x.val 255#24 → List Bool =>
    select (fun r => score firstWeights r.word + score (finisherWeights 0) (f r))
      (firstCandidates x)
      ⟨split24ChoiceWord x, split24ChoiceWord_length _, split24ChoiceWord_routes _⟩) hword

def referenceTail : RightColoring := ⟨tailTarget, ⟨Equiv.refl _, rfl⟩⟩

noncomputable def firstRepresentative (a : FirstCoordinates) : BalancedColoring :=
  referenceFirst.symm (a, referenceTail)

theorem representative_coordinates (a : FirstCoordinates) :
    (referenceFirst (firstRepresentative a)).1 = a :=
  congrArg Prod.fst (referenceFirst.apply_symm_apply (a, referenceTail))

theorem representative_mask (a : FirstCoordinates) :
    firstInput (firstRepresentative a) = a.1 :=
  (referenceFirst_mask _).symm.trans (congrArg Prod.fst (representative_coordinates a))

theorem representative_left (a : FirstCoordinates) :
    leftColoring (firstRepresentative a) = a.2.val :=
  (referenceFirst_left _).symm.trans (congrArg (fun x : FirstCoordinates => x.2.val)
    (representative_coordinates a))

noncomputable def firstCoordinateRoute (a : FirstCoordinates) : Route split24 a.1.val 255#24 :=
  firstRouteAt a.1 (firstRepresentative a) (representative_mask a)

theorem firstRoute_coordinates (q : BalancedColoring) (a : FirstCoordinates)
    (hq : (referenceFirst q).1 = a) (h : firstInput q = a.1) :
    firstRoute q = (h.symm ▸ firstCoordinateRoute a) := by
  have hl : leftColoring q = leftColoring (firstRepresentative a) :=
    (referenceFirst_left q).symm.trans
      ((congrArg (fun x : FirstCoordinates => x.2.val) hq).trans (representative_left a).symm)
  have he := firstRouteAt_eq h (representative_mask a) hl
  unfold firstCoordinateRoute at *
  rw [← he]
  have transfer (x : EightMask 24) (hx : firstInput q = x) :
      firstRoute q = (hx.symm ▸ firstRouteAt x q hx) := by
    subst x
    rfl
  exact transfer a.1 h

noncomputable def tailPermutation (a : FirstCoordinates) : Equiv.Perm (Fin 16) :=
  (relativeFirstRoutes a.1 (firstCoordinateRoute a)).choose_spec.choose

theorem rightInput_coordinates (q : BalancedColoring) (a : FirstCoordinates)
    (hq : (referenceFirst q).1 = a) :
    rightInput q = permuteRight (tailPermutation a) (referenceFirst q).2 := by
  have h : firstInput q = a.1 :=
    (referenceFirst_mask q).symm.trans (congrArg Prod.fst hq)
  have hr := ((relativeFirstRoutes a.1 (firstCoordinateRoute a)).choose_spec.choose_spec q h).2
  apply Subtype.ext
  change firstRight q (firstRoute q) = (referenceFirst q).2.val ∘ tailPermutation a
  rw [firstRoute_coordinates q a hq h, referenceFirst_right]
  exact hr

noncomputable def lookaheadCoordinates : BalancedColoring ≃ FirstCoordinates × RightColoring :=
  referenceFirst.trans
    { toFun := fun (a, q) => (a, permuteRight (tailPermutation a) q)
      invFun := fun (a, q) => (a, (permuteRight (tailPermutation a)).symm q)
      left_inv := fun (a, q) =>
        Prod.ext rfl ((permuteRight (tailPermutation a)).symm_apply_apply q)
      right_inv := fun (a, q) =>
        Prod.ext rfl ((permuteRight (tailPermutation a)).apply_symm_apply q) }

theorem lookaheadCoordinates_right (q : BalancedColoring) :
    (lookaheadCoordinates q).2 = rightInput q :=
  (rightInput_coordinates q (referenceFirst q).1 rfl).symm

noncomputable def firstWord (q : BalancedColoring) : List Bool :=
  (firstRoute q).word ++ finishFirstAfter q (firstRoute q)

noncomputable def secondWord (q : RightColoring) : List Bool :=
  let r := secondRoute q
  r.word ++ finishSecondAfter q r ++ finishThirdAfter q r

noncomputable def firstLocalWord (a : FirstCoordinates) : List Bool :=
  firstWord (firstRepresentative a)

noncomputable def secondLocalWord (a : SecondCoordinates) : List Bool :=
  secondWord (referenceSecond.symm a)

theorem firstWord_coordinates (q : BalancedColoring) (a : FirstCoordinates)
    (hq : (referenceFirst q).1 = a) : firstWord q = firstLocalWord a := by
  let q' := firstRepresentative a
  have hx : firstInput q = a.1 :=
    (referenceFirst_mask q).symm.trans (congrArg Prod.fst hq)
  have hx' := representative_mask a
  have hl : leftColoring q = leftColoring q' :=
    (referenceFirst_left q).symm.trans
      ((congrArg (fun x : FirstCoordinates => x.2.val) hq).trans (representative_left a).symm)
  let r := firstCoordinateRoute a
  obtain ⟨l, _, hrel⟩ := relativeFirstRoutes a.1 r
  have he : firstLeft q (hx.symm ▸ r) = firstLeft q' (hx'.symm ▸ r) := by
    rw [(hrel q hx).1, (hrel q' hx').1, hl]
  have hpair : (⟨firstLeft q (hx.symm ▸ r), (firstSplit_reorders q (hx.symm ▸ r)).1⟩ :
      PairColoring 0 1) = ⟨firstLeft q' (hx'.symm ▸ r), (firstSplit_reorders q' (hx'.symm ▸ r)).1⟩ :=
    Subtype.ext he
  have hword {x y : EightMask 24} (h : x = y) (v : Route split24 y.val 255#24) :
      (h.symm ▸ v : Route split24 x.val 255#24).word = v.word := by
    cases h
    rfl
  unfold firstLocalWord firstWord
  rw [firstRoute_coordinates q a hq hx,
    firstRoute_coordinates q' a (representative_coordinates a) hx']
  change (hx.symm ▸ r : Route split24 (firstInput q).val 255#24).word ++
      finishFirstAfter q (hx.symm ▸ r) =
    (hx'.symm ▸ r : Route split24 (firstInput q').val 255#24).word ++
      finishFirstAfter q' (hx'.symm ▸ r)
  rw [hword hx r, hword hx' r]
  simp only [finishFirstAfter]
  rw [hpair]

theorem secondWord_coordinates (q : RightColoring) :
    secondLocalWord (referenceSecond q) = secondWord q := by
  simp only [secondLocalWord, Equiv.symm_apply_apply]

theorem routeWord_append (q : BalancedColoring) :
    routeWord q = firstWord q ++ secondWord (rightInput q) := rfl

theorem firstWord_length (q : BalancedColoring) : (firstWord q).length = 31 := by
  unfold firstWord
  rw [List.length_append, (firstRoute q).length_eq]
  have h : (finisher 0 (pairMask (by decide)
    (⟨firstLeft q (firstRoute q), (firstSplit_reorders q (firstRoute q)).1⟩ :
      PairColoring 0 1))).word.length = (finish 0).length := (finisher 0 _).length_eq
  change split24.length + _ = _
  rw [finishFirstAfter, h]
  decide

end Rubik.Cube.Slotnet61.Lookahead
