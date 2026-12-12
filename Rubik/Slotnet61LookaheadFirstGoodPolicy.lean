module

public import Rubik.Slotnet61LookaheadFirstGoodPrefix
public import Rubik.Slotnet61LookaheadJointWord
public import Rubik.Slotnet61LookaheadFirstGoodCensus
import Mathlib.Tactic

/-! The constructive two-finalist route. Coarse scores nominate two splitters.
The three finisher palettes then decide whether to switch to the second route. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork PackedChoose

def proposalRightInput (q : BalancedColoring) (f : Route split24 (firstInput q).val 255#24) :
    RightColoring := ⟨firstRight q f, (firstSplit_reorders q f).2⟩

private theorem refinedSplit_reorders (q : RightColoring)
    (r : Route refinedSplit16 (secondMask q).val 255#16) :
    Reorders (pairTarget 2 3) (r.applyColors q.val ∘ Fin.castAdd 8) ∧
      Reorders (pairTarget 4 5) (r.applyColors q.val ∘ Fin.natAdd 8) := by
  apply (r.applyColors_reorders q.property).restrict secondFlag secondLeftFlag secondRightFlag
  exact pack_inj ((r.pack_applyColors secondFlag q.val rfl).trans (by decide))

private def preferredFinisher (g : Fin 3) (x : FourMask) : Route (refinedFinish g) x.val 15#8 :=
  ((rankedRoutes 15#8 1 (refinedFinish g) [if g = 0 then -1 else 1] x.val).head?).getD
    (Route.greedy _ _ _ (routes_of_binaryReachable_eq (refinedFinish_coverage g) x.property))

private theorem preferredFinisher_sorts (g : Fin 3) {a b : Color} (hab : a ≠ b)
    (q : PairColoring a b) :
    evalOptions (colorStages (refinedFinish g)) (preferredFinisher g (pairMask hab q)).word q.val =
      pairTarget a b := by
  rw [evalOptions_colorStages]
  exact sort_pair_of_mask hab q _ (preferredFinisher g (pairMask hab q)).routes

/-- A proposal specifies only the two coarse splitters. The finisher for
each palette is then chosen independently. -/
structure SplitterProposal (q : BalancedColoring) where
  first : Route split24 (firstInput q).val 255#24
  second : Route refinedSplit16 (secondMask (proposalRightInput q first)).val 255#16

private def firstFinisher {q : BalancedColoring} (p : SplitterProposal q) : List Bool :=
  (preferredFinisher 0 (pairMask (by decide : (0 : Color) ≠ 1)
    ⟨firstLeft q p.first, (firstSplit_reorders q p.first).1⟩)).word

private def leftFinisher {q : BalancedColoring} (p : SplitterProposal q) : List Bool :=
  let r := proposalRightInput q p.first
  (preferredFinisher 1 (pairMask (by decide : (2 : Color) ≠ 3)
    ⟨p.second.applyColors r.val ∘ Fin.castAdd 8, (refinedSplit_reorders r p.second).1⟩)).word

private def rightFinisher {q : BalancedColoring} (p : SplitterProposal q) : List Bool :=
  let r := proposalRightInput q p.first
  (preferredFinisher 2 (pairMask (by decide : (4 : Color) ≠ 5)
    ⟨p.second.applyColors r.val ∘ Fin.natAdd 8, (refinedSplit_reorders r p.second).2⟩)).word

def SplitterProposal.word {q : BalancedColoring} (p : SplitterProposal q) : List Bool :=
  p.first.word ++ firstFinisher p ++ (p.second.word ++ leftFinisher p ++ rightFinisher p)

def SplitterProposal.preferred {q : BalancedColoring} (p : SplitterProposal q) : Bool :=
  (firstFinisher p).head?.getD false &&
    (!(leftFinisher p).head?.getD false) && (!(rightFinisher p).head?.getD false)

private theorem finisher_length (g : Fin 3) (x : FourMask) :
    (preferredFinisher g x).word.length = 7 :=
  (preferredFinisher g x).length_eq.trans (by fin_cases g <;> decide)

theorem SplitterProposal.word_length {q : BalancedColoring} (p : SplitterProposal q) :
    p.word.length = 61 := by
  simp only [SplitterProposal.word, List.length_append, p.first.length_eq, p.second.length_eq,
    firstFinisher, leftFinisher, rightFinisher, finisher_length]
  decide

private theorem colorStages_append {n : Nat} (a b : List (SwapOptions n)) :
    colorStages (a ++ b) = colorStages a ++ colorStages b := List.map_append

private def refinedTailStages : List (Bool → Equiv.Perm (Fin 16 → Color)) :=
  colorStages refinedSplit16 ++
    ((colorStages (refinedFinish 1)).map (fun t b => onLeft (m := 8) (t b)) ++
    ((colorStages (refinedFinish 2)).map (fun t b => onRight (n := 8) (t b))))

private theorem proposal_stages :
    colorStages refinedOptions = colorStages split24 ++
      ((colorStages (refinedFinish 0)).map (fun t b => onLeft (m := 16) (t b)) ++
        (refinedTailStages.map (fun t b => onRight (n := 8) (t b)))) := by
  rw [packetStages_color]
  change colorStages (split24 ++ (refinedFinish 0).map (liftOptions (Fin.castAdd 16))) ++
    (colorStages (refinedSplit16 ++ (refinedFinish 1).map (liftOptions (Fin.castAdd 8)) ++
      (refinedFinish 2).map (liftOptions (Fin.natAdd 8)))).map _ = _
  simp only [refinedTailStages, colorStages_append, colorStages_lift_left,
    colorStages_lift_right, List.append_assoc]

private theorem splitter_eval {n : ℕ} {stages : List (SwapOptions n)} {a b : BitVec n}
    (r : Route stages a b) (q : Fin n → Color) :
    evalOptions (colorStages stages) r.word q = r.applyColors q := by
  rw [evalOptions_colorStages]
  rfl

set_option maxHeartbeats 900000 in
theorem SplitterProposal.sorts {q : BalancedColoring} (p : SplitterProposal q) :
    evalOptions (colorStages refinedOptions) p.word q.val = orbitTarget := by
  let f := p.first
  let r := proposalRightInput q f
  let s := p.second
  let a := firstFinisher p
  let b := leftFinisher p
  let c := rightFinisher p
  let X := colorStages (refinedFinish 0)
  let Y := colorStages (refinedFinish 1)
  let Z := colorStages (refinedFinish 2)
  have hA : evalOptions X a (firstLeft q f) = pairTarget 0 1 :=
    preferredFinisher_sorts 0 (by decide) ⟨_, (firstSplit_reorders q f).1⟩
  have hB : evalOptions Y b (s.applyColors r.val ∘ Fin.castAdd 8) = pairTarget 2 3 :=
    preferredFinisher_sorts 1 (by decide) ⟨_, (refinedSplit_reorders r s).1⟩
  have hC : evalOptions Z c (s.applyColors r.val ∘ Fin.natAdd 8) = pairTarget 4 5 :=
    preferredFinisher_sorts 2 (by decide) ⟨_, (refinedSplit_reorders r s).2⟩
  have hla : a.length = X.length := by
    simp only [a, X, firstFinisher, colorStages, List.length_map, finisher_length]
    decide
  have hlb : b.length = Y.length := by
    simp only [b, Y, leftFinisher, colorStages, List.length_map, finisher_length]
    decide
  have hlf : f.word.length = (colorStages split24).length := by
    simpa only [colorStages, List.length_map] using f.length_eq
  have hls : s.word.length = (colorStages refinedSplit16).length := by
    simpa only [colorStages, List.length_map] using s.length_eq
  have htail : evalOptions refinedTailStages (s.word ++ (b ++ c)) r.val = tailTarget := by
    unfold refinedTailStages
    rw [evalOptions_append _ _ _ _ hls, evalOptions_append _ _ _ _ (by simpa using hlb),
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, splitter_eval,
      ← (groups 8 8 Color).symm_apply_apply (s.applyColors r.val)]
    rw [evalOptions_left,
      show ((groups 8 8 Color) (s.applyColors r.val)).1 = s.applyColors r.val ∘ Fin.castAdd 8 from rfl,
      hB, evalOptions_right,
      show ((groups 8 8 Color) (s.applyColors r.val)).2 = s.applyColors r.val ∘ Fin.natAdd 8 from rfl, hC]
    rfl
  have hword : p.word = f.word ++ (a ++ (s.word ++ (b ++ c))) := by
    simp only [SplitterProposal.word, f, a, s, b, c, List.append_assoc]
  rw [proposal_stages, hword, evalOptions_append _ _ _ _ hlf,
    evalOptions_append _ _ _ _ (by simpa using hla), Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    splitter_eval, ← (groups 8 16 Color).symm_apply_apply (f.applyColors q.val)]
  rw [evalOptions_left, show ((groups 8 16 Color) (f.applyColors q.val)).1 = firstLeft q f from rfl,
    hA, evalOptions_right, show ((groups 8 16 Color) (f.applyColors q.val)).2 = r.val from rfl, htail]
  rfl

/-- Try the second proposal when it meets the three preferred decisions and
the first proposal fails at least one. On every input the chosen word sorts. -/
def firstGoodPolicy
    (first second : (q : BalancedColoring) → SplitterProposal q) : RoutingPolicy where
  word q := (if !(first q).preferred && (second q).preferred then second q else first q).word
  length_eq q := by split <;> exact SplitterProposal.word_length _
  sorts q := by split <;> exact SplitterProposal.sorts _

private def firstGoodTailPrices : List ℤ :=
  [41965, 34466, 7900, -19703, 3579, -5124]

private def wordNumber : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * wordNumber bs

private def tailSupports := suffixSupports 255#16 refinedSplit16
private def prefixSuffixSupports := suffixSupports 255#24 (split24.drop 2)

private def tailProposal (x : EightMask 16) : Route refinedSplit16 x.val 255#16 :=
  ((rankedWithSupports 255#16 1 refinedSplit16 tailSupports firstGoodTailPrices x.val).head?).getD
    (Route.greedy _ _ _ (routes_of_binaryReachable_eq refinedSplit16_coverage x.property))

private def completeProposal (q : BalancedColoring)
    (f : Route split24 (firstInput q).val 255#24) : SplitterProposal q :=
  ⟨f, tailProposal (secondMask (proposalRightInput q f))⟩

private def finalistPrice {q : BalancedColoring} (p : SplitterProposal q) : ℤ :=
  (if p.first.word[2]?.getD false then 9890 else 0) +
    score firstGoodTailPrices p.second.word

private def rankFinalists (q : BalancedColoring) : List (SplitterProposal q) :=
  let x := (firstInput q).val
  let choices := rankedWithSupports 255#24 (2 ^ 22) (split24.drop 2)
    prefixSuffixSupports [] (firstGoodAfterPrefix x)
  let proposals := choices.map fun r => completeProposal q (firstGoodExtend x r)
  proposals.mergeSort fun a b => decide (finalistPrice a < finalistPrice b ∨
    finalistPrice a = finalistPrice b ∧ wordNumber a.first.word ≤ wordNumber b.first.word)

private def fallbackProposal (q : BalancedColoring) : SplitterProposal q :=
  let x := firstInput q
  let r := Route.greedy _ _ _ (firstGoodPrefix_routes x.val x.property)
  completeProposal q (firstGoodExtend x.val r)

private def finalists (q : BalancedColoring) : SplitterProposal q × SplitterProposal q :=
  match rankFinalists q with
  | [] => (fallbackProposal q, fallbackProposal q)
  | [a] => (a, a)
  | a :: b :: _ => (a, b)

/-- The two-finalist policy whose rates are counted by the first-good census. -/
def twoFinalistPolicy : RoutingPolicy :=
  firstGoodPolicy (fun q => (finalists q).1) (fun q => (finalists q).2)

abbrev FirstGoodKey := Fin firstPacketSize × CoarseTail
abbrev FirstGoodPalettes := Fin paletteSize × TailPalettes

/-- Reorder the input coordinates so that the two coarse masks precede
the three palettes. -/
@[expose] noncomputable def firstGoodDomain : FirstGoodKey × FirstGoodPalettes ≃ BalancedColoring :=
  (show FirstGoodKey × FirstGoodPalettes ≃ JointKey × TailPalettes from
    { toFun := fun p => (((p.2.1, p.1.1), p.1.2), p.2.2)
      invFun := fun p => ((p.1.1.2, p.1.2), p.1.1.1, p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans jointDomain

theorem firstGoodDomain_apply (k : FirstGoodKey) (p : FirstGoodPalettes) :
    firstGoodDomain (k, p) = firstDomain ((p.1, k.1), tailDomain (k.2, p.2)) := by rfl

theorem firstGoodDomain_firstMask (k : FirstGoodKey) (p : FirstGoodPalettes) :
    (firstInput (firstGoodDomain (k, p))).val = unrankBits 24 8 k.1.val := by
  change pack (firstFlag ∘ (firstGoodDomain (k, p)).val) = _
  rw [firstGoodDomain_apply, firstDomain_def]
  exact ordinalColoring_pack firstFlag firstLeftFlag firstRightFlag _ _

private def zeroPalette : Fin paletteSize := ⟨0, by decide⟩

/-- The tail mask after a candidate first splitter depends only on the two
coarse masks. -/
def firstGoodTailMask (k : FirstGoodKey) (word : List Bool) : BitVec 16 :=
  pack (eval colorSwap (chosenSwaps split24 word)
    (inputTailFlags ((zeroPalette, k.1), k.2)) ∘ Fin.natAdd 8)

set_option maxHeartbeats 1200000 in
theorem firstGoodTailMask_eq (k : FirstGoodKey) (p : FirstGoodPalettes)
    (r : Route split24 (firstInput (firstGoodDomain (k, p))).val 255#24) :
    (secondMask (proposalRightInput (firstGoodDomain (k, p)) r)).val =
      firstGoodTailMask k r.word := by
  unfold secondMask proposalRightInput firstRight Route.applyColors
  dsimp only
  have h : inputTailFlags ((zeroPalette, k.1), k.2) =
      secondFlag ∘ (firstGoodDomain (k, p)).val := by
    rw [firstGoodDomain_apply, ← jointDomain_apply ((p.1, k.1), k.2) p.2]
    exact inputTailFlags_eq ((p.1, k.1), k.2) p.2
  rw [firstGoodTailMask, h, eval_flags]
  rfl

/-- Two words and their binary routing proofs describe one proposal on the
whole palette fiber. No word is chosen in response to a hidden palette. -/
structure CoarseProposal (k : FirstGoodKey) where
  first : Route split24 (unrankBits 24 8 k.1.val) 255#24
  second : Route refinedSplit16 (firstGoodTailMask k first.word) 255#16

@[expose] noncomputable def CoarseProposal.lift (k : FirstGoodKey)
    (w : CoarseProposal k) (p : FirstGoodPalettes) : SplitterProposal (firstGoodDomain (k, p)) :=
  let first : Route split24 (firstInput (firstGoodDomain (k, p))).val 255#24 :=
    ⟨w.first.word, w.first.length_eq, (firstGoodDomain_firstMask k p).symm ▸ w.first.routes⟩
  { first
    second := ⟨w.second.word, w.second.length_eq,
      (firstGoodTailMask_eq k p first).symm ▸ w.second.routes⟩ }

@[simp] theorem CoarseProposal.lift_first_word (k : FirstGoodKey)
    (w : CoarseProposal k) (p : FirstGoodPalettes) :
    (w.lift k p).first.word = w.first.word := by rfl

@[simp] theorem CoarseProposal.lift_second_word (k : FirstGoodKey)
    (w : CoarseProposal k) (p : FirstGoodPalettes) :
    (w.lift k p).second.word = w.second.word := by rfl

private theorem ordinalColoring_flag_congr {n m : ℕ} {a : Fin n → Color} {b : Fin m → Color}
    (k : Fin ((n + m).choose n)) (flag : Color → Bool)
    (p q : Colorings a × Colorings b)
    (hl : flag ∘ p.1.val = flag ∘ q.1.val) (hr : flag ∘ p.2.val = flag ∘ q.2.val) :
    flag ∘ (ordinalColoring k p).val = flag ∘ (ordinalColoring k q).val := by
  funext i
  simp only [Function.comp_apply, ordinalColoring_apply]
  cases orderedWires (unrank _ _ k) i with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j

private theorem constantFlag_of_reorders {n : Nat} {a : Fin n → Color}
    (p : Colorings a) (flag : Color → Bool) (h : ∀ i, flag (a i) = false) :
    flag ∘ p.val = fun _ => false := by
  obtain ⟨s, hs⟩ := p.property
  funext i
  change flag (p.val i) = false
  rw [hs]
  exact h (s i)

def isColor (a : Color) (b : Color) : Bool := decide (b = a)

theorem firstGood_firstFlag_congr (k : FirstGoodKey) (p q : FirstGoodPalettes)
    (h : p.1 = q.1) :
    isColor 0 ∘ (firstGoodDomain (k, p)).val = isColor 0 ∘ (firstGoodDomain (k, q)).val := by
  rw [firstGoodDomain_apply, firstGoodDomain_apply, firstDomain_def, firstDomain_def]
  apply ordinalColoring_flag_congr
  · rw [h]
  · rw [constantFlag_of_reorders (tailDomain (k.2, p.2)) _ (by decide),
      constantFlag_of_reorders (tailDomain (k.2, q.2)) _ (by decide)]

theorem firstGood_leftFlag_congr (k : FirstGoodKey) (p q : FirstGoodPalettes)
    (h : p.2.1 = q.2.1) :
    isColor 2 ∘ (firstGoodDomain (k, p)).val = isColor 2 ∘ (firstGoodDomain (k, q)).val := by
  rw [firstGoodDomain_apply, firstGoodDomain_apply, firstDomain_def, firstDomain_def]
  apply ordinalColoring_flag_congr
  · rw [constantFlag_of_reorders (paletteOrdinal (by decide) p.1 : PairColoring 0 1) _ (by decide),
      constantFlag_of_reorders (paletteOrdinal (by decide) q.1 : PairColoring 0 1) _ (by decide)]
  · rw [tailDomain_apply, tailDomain_apply, secondDomain_def, secondDomain_def]
    apply ordinalColoring_flag_congr
    · rw [h]
    · rw [constantFlag_of_reorders (paletteOrdinal (by decide) p.2.2 : PairColoring 4 5) _ (by decide),
        constantFlag_of_reorders (paletteOrdinal (by decide) q.2.2 : PairColoring 4 5) _ (by decide)]

theorem firstGood_rightFlag_congr (k : FirstGoodKey) (p q : FirstGoodPalettes)
    (h : p.2.2 = q.2.2) :
    isColor 4 ∘ (firstGoodDomain (k, p)).val = isColor 4 ∘ (firstGoodDomain (k, q)).val := by
  rw [firstGoodDomain_apply, firstGoodDomain_apply, firstDomain_def, firstDomain_def]
  apply ordinalColoring_flag_congr
  · rw [constantFlag_of_reorders (paletteOrdinal (by decide) p.1 : PairColoring 0 1) _ (by decide),
      constantFlag_of_reorders (paletteOrdinal (by decide) q.1 : PairColoring 0 1) _ (by decide)]
  · rw [tailDomain_apply, tailDomain_apply, secondDomain_def, secondDomain_def]
    apply ordinalColoring_flag_congr
    · rw [constantFlag_of_reorders (paletteOrdinal (by decide) p.2.1 : PairColoring 2 3) _ (by decide),
        constantFlag_of_reorders (paletteOrdinal (by decide) q.2.1 : PairColoring 2 3) _ (by decide)]
    · rw [h]

private theorem pairMask_eq_of_flag {a b : Color} (hab : a ≠ b)
    (p q : PairColoring a b) (h : isColor a ∘ p.val = isColor a ∘ q.val) :
    pairMask hab p = pairMask hab q :=
  Subtype.ext (congrArg pack h)

private theorem firstProposalFlag_congr (k : FirstGoodKey) (w : CoarseProposal k)
    (p q : FirstGoodPalettes) (flag : Color → Bool)
    (h : flag ∘ (firstGoodDomain (k, p)).val = flag ∘ (firstGoodDomain (k, q)).val) :
    flag ∘ (w.lift k p).first.applyColors (firstGoodDomain (k, p)).val =
      flag ∘ (w.lift k q).first.applyColors (firstGoodDomain (k, q)).val := by
  simp only [Route.applyColors, CoarseProposal.lift_first_word, ← eval_flags, h]

private theorem secondProposalFlag_congr (k : FirstGoodKey) (w : CoarseProposal k)
    (p q : FirstGoodPalettes) (flag : Color → Bool)
    (h : flag ∘ (firstGoodDomain (k, p)).val = flag ∘ (firstGoodDomain (k, q)).val) :
    flag ∘ (w.lift k p).second.applyColors
        (proposalRightInput (firstGoodDomain (k, p)) (w.lift k p).first).val =
      flag ∘ (w.lift k q).second.applyColors
        (proposalRightInput (firstGoodDomain (k, q)) (w.lift k q).first).val := by
  simp only [Route.applyColors, CoarseProposal.lift_second_word, ← eval_flags]
  have hr := congrArg (fun f : Fin 24 → Bool => f ∘ Fin.natAdd (m := 16) 8)
    (firstProposalFlag_congr k w p q flag h)
  have hq : flag ∘ (proposalRightInput (firstGoodDomain (k, p)) (w.lift k p).first).val =
      flag ∘ (proposalRightInput (firstGoodDomain (k, q)) (w.lift k q).first).val := hr
  rw [hq]

private theorem coarseFirstFinisher_congr (k : FirstGoodKey) (w : CoarseProposal k)
    (p q : FirstGoodPalettes) (h : p.1 = q.1) :
    firstFinisher (w.lift k p) = firstFinisher (w.lift k q) := by
  unfold firstFinisher
  apply congrArg (fun x : FourMask => (preferredFinisher 0 x).word)
  apply pairMask_eq_of_flag
  exact congrArg (fun f : Fin 24 → Bool => f ∘ Fin.castAdd 16)
    (firstProposalFlag_congr k w p q (isColor 0) (firstGood_firstFlag_congr k p q h))

private theorem coarseLeftFinisher_congr (k : FirstGoodKey) (w : CoarseProposal k)
    (p q : FirstGoodPalettes) (h : p.2.1 = q.2.1) :
    leftFinisher (w.lift k p) = leftFinisher (w.lift k q) := by
  unfold leftFinisher
  apply congrArg (fun x : FourMask => (preferredFinisher 1 x).word)
  apply pairMask_eq_of_flag
  exact congrArg (fun f : Fin 16 → Bool => f ∘ Fin.castAdd 8)
    (secondProposalFlag_congr k w p q (isColor 2) (firstGood_leftFlag_congr k p q h))

private theorem coarseRightFinisher_congr (k : FirstGoodKey) (w : CoarseProposal k)
    (p q : FirstGoodPalettes) (h : p.2.2 = q.2.2) :
    rightFinisher (w.lift k p) = rightFinisher (w.lift k q) := by
  unfold rightFinisher
  apply congrArg (fun x : FourMask => (preferredFinisher 2 x).word)
  apply pairMask_eq_of_flag
  exact congrArg (fun f : Fin 16 → Bool => f ∘ Fin.natAdd (m := 8) 8)
    (secondProposalFlag_congr k w p q (isColor 4) (firstGood_rightFlag_congr k p q h))

/-- Fix the two coarse routes and read each bad palette independently. -/
noncomputable def CoarseProposal.badSets (k : FirstGoodKey) (w : CoarseProposal k) :
    FinisherBadSets (Fin paletteSize) (Fin paletteSize) (Fin paletteSize) :=
  { first := Finset.univ.filter fun a => !(firstFinisher (w.lift k (a, zeroPalette, zeroPalette))).head?.getD false
    left := Finset.univ.filter fun b => (leftFinisher (w.lift k (zeroPalette, b, zeroPalette))).head?.getD false
    right := Finset.univ.filter fun c => (rightFinisher (w.lift k (zeroPalette, zeroPalette, c))).head?.getD false }

theorem CoarseProposal.preferred_iff (k : FirstGoodKey) (w : CoarseProposal k)
    (p : FirstGoodPalettes) :
    (w.lift k p).preferred = true ↔ p ∈ (w.badSets k).good := by
  unfold SplitterProposal.preferred
  simp only [FinisherBadSets.good, CoarseProposal.badSets, Finset.mem_product, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [coarseFirstFinisher_congr k w p (p.1, zeroPalette, zeroPalette) rfl,
    coarseLeftFinisher_congr k w p (zeroPalette, p.2.1, zeroPalette) rfl,
    coarseRightFinisher_congr k w p (zeroPalette, zeroPalette, p.2.2) rfl]
  simp [and_assoc]


/-- The ten stages that remain after the two mask-only prefix decisions. -/
inductive FirstGoodStage where
  | firstSplitter
  | tailSplitter (position : Fin 6)
  | finisher (group : Fin 3)

def FirstGoodStage.index : FirstGoodStage → Nat
  | .firstSplitter => 2
  | .tailSplitter i => 31 + i.val
  | .finisher g => if g = 0 then 24 else 40 + 7 * g.val

def FirstGoodStage.flip : FirstGoodStage → Bool
  | .firstSplitter => false
  | .tailSplitter i => (i == 3) || (i == 5)
  | .finisher g => g == 0

def CoarseProposal.decision {k : FirstGoodKey} (a b : CoarseProposal k)
    (stage : FirstGoodStage) : CensusDecision :=
  match stage with
  | .firstSplitter => .splitter (a.first.word[2]?.getD false) (b.first.word[2]?.getD false)
  | .tailSplitter i => .splitter
      (a.second.word[i.val]?.getD false ^^ stage.flip)
      (b.second.word[i.val]?.getD false ^^ stage.flip)
  | .finisher g => if g = 0 then .firstFinisher else if g = 1 then .leftFinisher else .rightFinisher

private theorem word_lengths {q : BalancedColoring} (p : SplitterProposal q) :
    p.first.word.length = 24 ∧ p.second.word.length = 16 ∧
      (firstFinisher p).length = 7 ∧ (leftFinisher p).length = 7 ∧
      (rightFinisher p).length = 7 :=
  ⟨p.first.length_eq.trans (by decide), p.second.length_eq.trans (by decide),
    finisher_length _ _, finisher_length _ _, finisher_length _ _⟩

private theorem proposalBit_eq {q : BalancedColoring} (p : SplitterProposal q)
    (stage : FirstGoodStage) :
    p.word[stage.index]?.getD false =
      match stage with
      | .firstSplitter => p.first.word[2]?.getD false
      | .tailSplitter i => p.second.word[i.val]?.getD false
      | .finisher g =>
        if g = 0 then (firstFinisher p).head?.getD false else
        if g = 1 then (leftFinisher p).head?.getD false else (rightFinisher p).head?.getD false := by
  obtain ⟨ha, hb, hc, hd, _⟩ := word_lengths p
  cases stage with
  | firstSplitter =>
    simp [FirstGoodStage.index, SplitterProposal.word, List.append_assoc, List.getElem?_append, ha]
  | tailSplitter i =>
    have h := i.isLt
    have hi : (31 + i.val - 24 - 7) = i.val := by omega
    have hh : ¬ 31 + i.val < 24 := by omega
    have hk : ¬ 31 + i.val - 24 < 7 := by omega
    have hl : i.val < 16 := by omega
    simp [FirstGoodStage.index, SplitterProposal.word, List.append_assoc, List.getElem?_append,
      ha, hb, hc, hi, hh, hk, hl]
  | finisher g =>
    fin_cases g <;> simp [FirstGoodStage.index, SplitterProposal.word, List.append_assoc,
      List.getElem?_append, ha, hb, hc, hd, List.head?_eq_getElem?]

private theorem useSecond_iff (k : FirstGoodKey) (a b : CoarseProposal k) (p : FirstGoodPalettes) :
    (!(a.lift k p).preferred && (b.lift k p).preferred) = true ↔
      p ∈ secondWinners (a.badSets k) (b.badSets k) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', secondWinners, Finset.mem_sdiff,
    ← CoarseProposal.preferred_iff]
  cases (a.lift k p).preferred <;> simp [and_comm]

private theorem firstFinisherBad_iff (k : FirstGoodKey) (a : CoarseProposal k) (p : FirstGoodPalettes) :
    p.1 ∈ (a.badSets k).first ↔ (!(firstFinisher (a.lift k p)).head?.getD false) = true := by
  simp [CoarseProposal.badSets, coarseFirstFinisher_congr k a p (p.1, zeroPalette, zeroPalette) rfl]

private theorem leftFinisherBad_iff (k : FirstGoodKey) (a : CoarseProposal k) (p : FirstGoodPalettes) :
    p.2.1 ∈ (a.badSets k).left ↔ (leftFinisher (a.lift k p)).head?.getD false = true := by
  simp [CoarseProposal.badSets, coarseLeftFinisher_congr k a p (zeroPalette, p.2.1, zeroPalette) rfl]

private theorem rightFinisherBad_iff (k : FirstGoodKey) (a : CoarseProposal k) (p : FirstGoodPalettes) :
    p.2.2 ∈ (a.badSets k).right ↔ (rightFinisher (a.lift k p)).head?.getD false = true := by
  simp [CoarseProposal.badSets, coarseRightFinisher_congr k a p (zeroPalette, zeroPalette, p.2.2) rfl]

private theorem proposalBranch_eq (k : FirstGoodKey) (a b : CoarseProposal k) (p : FirstGoodPalettes)
    (stage : FirstGoodStage) (takeSecond : Bool) :
    ((if takeSecond then b.lift k p else a.lift k p).word[stage.index]?.getD false ^^ stage.flip) =
      match a.decision b stage with
      | .splitter x y => if takeSecond then y else x
      | .firstFinisher => decide (p.1 ∈ ((if takeSecond then b else a).badSets k).first)
      | .leftFinisher => decide (p.2.1 ∈ ((if takeSecond then b else a).badSets k).left)
      | .rightFinisher => decide (p.2.2 ∈ ((if takeSecond then b else a).badSets k).right) := by
  cases takeSecond <;> cases stage with
  | firstSplitter =>
    simp [proposalBit_eq, CoarseProposal.decision, FirstGoodStage.flip]
  | tailSplitter i =>
    simp [proposalBit_eq, CoarseProposal.decision]
  | finisher g =>
    fin_cases g <;> simp [proposalBit_eq, CoarseProposal.decision, FirstGoodStage.flip,
      firstFinisherBad_iff, leftFinisherBad_iff, rightFinisherBad_iff]


private noncomputable def liftProposals (a : (k : FirstGoodKey) → CoarseProposal k) :
    (q : BalancedColoring) → SplitterProposal q :=
  Equiv.piCongrLeft SplitterProposal firstGoodDomain (fun p => (a p.1).lift p.1 p.2)

/-- Turn two verified proposals per coarse key into a sorting policy. -/
noncomputable def coarseFirstGoodPolicy (a b : (k : FirstGoodKey) → CoarseProposal k) : RoutingPolicy :=
  firstGoodPolicy (liftProposals a) (liftProposals b)

private theorem liftProposals_apply (a : (k : FirstGoodKey) → CoarseProposal k)
    (k : FirstGoodKey) (p : FirstGoodPalettes) :
    liftProposals a (firstGoodDomain (k, p)) = (a k).lift k p :=
  Equiv.piCongrLeft_apply_apply _ _ _ (k, p)

private theorem firstGoodPolicy_word (a b : (q : BalancedColoring) → SplitterProposal q)
    (q : BalancedColoring) :
    (firstGoodPolicy a b).word q =
      (if !(a q).preferred && (b q).preferred then b q else a q).word := rfl

set_option maxHeartbeats 1200000 in
private theorem coarseFirstGoodPolicy_event (a b : (k : FirstGoodKey) → CoarseProposal k)
    (k : FirstGoodKey) (p : FirstGoodPalettes) (s : FirstGoodStage) :
    (((coarseFirstGoodPolicy a b).word (firstGoodDomain (k, p)))[s.index]?.getD false ^^ s.flip) =
      ((a k).badSets k).event ((b k).badSets k) ((a k).decision (b k) s) p := by
  have h : (!(a k |>.lift k p).preferred && (b k |>.lift k p).preferred) =
      decide (p ∈ secondWinners ((a k).badSets k) ((b k).badSets k)) := by
    apply Bool.eq_iff_iff.mpr
    exact by simpa only [decide_eq_true_eq] using (useSecond_iff k (a k) (b k) p)
  simp only [coarseFirstGoodPolicy, firstGoodPolicy_word, liftProposals_apply, h]
  apply (proposalBranch_eq k (a k) (b k) p s (decide
    (p ∈ secondWinners ((a k).badSets k) ((b k).badSets k)))).trans
  unfold FinisherBadSets.event
  have hChoose (t : Bool) (d : CensusDecision) :
      (match d with
      | .splitter x y => if t then y else x
      | .firstFinisher => decide (p.1 ∈ ((if t then b k else a k).badSets k).first)
      | .leftFinisher => decide (p.2.1 ∈ ((if t then b k else a k).badSets k).left)
      | .rightFinisher => decide (p.2.2 ∈ ((if t then b k else a k).badSets k).right)) =
      (match d with
      | .splitter x y => if t then y else x
      | .firstFinisher => if t then decide (p.1 ∈ ((b k).badSets k).first)
        else decide (p.1 ∈ ((a k).badSets k).first)
      | .leftFinisher => if t then decide (p.2.1 ∈ ((b k).badSets k).left)
        else decide (p.2.1 ∈ ((a k).badSets k).left)
      | .rightFinisher => if t then decide (p.2.2 ∈ ((b k).badSets k).right)
        else decide (p.2.2 ∈ ((a k).badSets k).right)) := by
    cases t <;> cases d <;> rfl
  exact hChoose (decide (p ∈ secondWinners ((a k).badSets k) ((b k).badSets k)))
    ((a k).decision (b k) s)

/-- The ten branch frequencies of a coarse two-finalist policy are sums of
rectangle counts. Each summand depends on the finalist words and three palette overlaps. -/
theorem coarseFirstGoodPolicy_count (a b : (k : FirstGoodKey) → CoarseProposal k) (s : FirstGoodStage) :
    (Finset.univ.filter (fun q => ((coarseFirstGoodPolicy a b).word q)[s.index]?.getD false ^^ s.flip)).card =
      ∑ k : FirstGoodKey, ((a k).badSets k).count ((b k).badSets k) ((a k).decision (b k) s) := by
  calc
    _ = ∑ x : FirstGoodKey × FirstGoodPalettes, if
        ((coarseFirstGoodPolicy a b).word (firstGoodDomain x))[s.index]?.getD false ^^ s.flip then 1 else 0 := by
      rw [Finset.card_filter]
      let f (q : BalancedColoring) : Nat :=
        if ((coarseFirstGoodPolicy a b).word q)[s.index]?.getD false ^^ s.flip then 1 else 0
      exact (Fintype.sum_equiv firstGoodDomain (fun x => f (firstGoodDomain x)) f (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      rw [← FinisherBadSets.count_eq, Finset.card_filter]
      simp only [coarseFirstGoodPolicy_event]

/-- One of the two complementary bad palettes for each failed bipartition. -/
def badPaletteRepresentatives (g : Fin 3) : List Nat :=
  if g = 0 then [23, 86, 106] else
  if g = 1 then [102, 106, 114] else [39, 45, 78]

def badPaletteMasks (g : Fin 3) : List Nat :=
  let reps := badPaletteRepresentatives g
  reps ++ reps.map (fun x => 255 - x)

theorem badPaletteMasks_count (g : Fin 3) :
    (Finset.univ.filter (fun x : FourMask => (badPaletteMasks g).contains x.val.toNat)).card = 6 := by
  fin_cases g <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem preferredFinisher_badMask (g : Fin 3) (j : Fin paletteSize) :
    ((preferredFinisher g (weightOrdinal 8 4 j)).word.head?.getD false ^^ (g == 0)) =
      (badPaletteMasks g).contains (paletteMask j.val).toNat := by
  revert g j
  decide +kernel

/-- The palette tested by the finisher after the two splitter words have run. -/
def SplitterProposal.finisherMask {q : BalancedColoring} (p : SplitterProposal q) (g : Fin 3) :
    FourMask :=
  if g = 0 then pairMask (by decide : (0 : Color) ≠ 1)
    ⟨firstLeft q p.first, (firstSplit_reorders q p.first).1⟩
  else
    let r := proposalRightInput q p.first
    if g = 1 then pairMask (by decide : (2 : Color) ≠ 3)
      ⟨p.second.applyColors r.val ∘ Fin.castAdd 8, (refinedSplit_reorders r p.second).1⟩
    else pairMask (by decide : (4 : Color) ≠ 5)
      ⟨p.second.applyColors r.val ∘ Fin.natAdd 8, (refinedSplit_reorders r p.second).2⟩

private theorem preferredFinisher_mask_number (g : Fin 3) (x : FourMask) :
    ((preferredFinisher g x).word.head?.getD false ^^ (g == 0)) =
      (badPaletteMasks g).contains x.val.toNat := by
  obtain ⟨j, rfl⟩ := (weightOrdinal 8 4).surjective x
  exact preferredFinisher_badMask g j

theorem CoarseProposal.mem_bad_first_iff {k : FirstGoodKey} (w : CoarseProposal k) (p : FirstGoodPalettes) :
    p.1 ∈ (w.badSets k).first ↔
      (badPaletteMasks 0).contains ((w.lift k p).finisherMask 0).val.toNat = true := by
  rw [firstFinisherBad_iff]
  have h := preferredFinisher_mask_number 0 ((w.lift k p).finisherMask 0)
  have hw : (preferredFinisher 0 ((w.lift k p).finisherMask 0)).word = firstFinisher (w.lift k p) := by
    unfold SplitterProposal.finisherMask firstFinisher
    rw [ite_eq_left (show (0 : Fin 3) = 0 from rfl)]
  have he : ((0 : Fin 3) == 0) = true := by decide
  rw [hw, he, Bool.xor_true] at h
  rw [h]

theorem CoarseProposal.mem_bad_left_iff {k : FirstGoodKey} (w : CoarseProposal k) (p : FirstGoodPalettes) :
    p.2.1 ∈ (w.badSets k).left ↔
      (badPaletteMasks 1).contains ((w.lift k p).finisherMask 1).val.toNat = true := by
  rw [leftFinisherBad_iff]
  have h := preferredFinisher_mask_number 1 ((w.lift k p).finisherMask 1)
  have hw : (preferredFinisher 1 ((w.lift k p).finisherMask 1)).word = leftFinisher (w.lift k p) := by
    unfold SplitterProposal.finisherMask leftFinisher
    rw [ite_eq_right (show (1 : Fin 3) ≠ 0 by decide)]
    dsimp only
    rw [ite_eq_left (show (1 : Fin 3) = 1 from rfl)]
  have he : ((1 : Fin 3) == 0) = false := by decide
  rw [hw, he, Bool.xor_false] at h
  rw [h]

theorem CoarseProposal.mem_bad_right_iff {k : FirstGoodKey} (w : CoarseProposal k) (p : FirstGoodPalettes) :
    p.2.2 ∈ (w.badSets k).right ↔
      (badPaletteMasks 2).contains ((w.lift k p).finisherMask 2).val.toNat = true := by
  rw [rightFinisherBad_iff]
  have h := preferredFinisher_mask_number 2 ((w.lift k p).finisherMask 2)
  have hw : (preferredFinisher 2 ((w.lift k p).finisherMask 2)).word = rightFinisher (w.lift k p) := by
    unfold SplitterProposal.finisherMask rightFinisher
    rw [ite_eq_right (show (2 : Fin 3) ≠ 0 by decide)]
    dsimp only
    rw [ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)]
  have he : ((2 : Fin 3) == 0) = false := by decide
  rw [hw, he, Bool.xor_false] at h
  rw [h]


/-- A fixed pair of coarse words permutes the hidden palettes. The three
finisher masks together determine all three original palettes. -/
theorem CoarseProposal.finisherMasks_injective (k : FirstGoodKey) (w : CoarseProposal k) :
    Function.Injective (fun p : FirstGoodPalettes => fun g : Fin 3 => (w.lift k p).finisherMask g) := by
  intro px py h
  let qx := firstGoodDomain (k, px)
  let qy := firstGoodDomain (k, py)
  let rx := w.lift k px
  let ry := w.lift k py
  let tx := proposalRightInput qx rx.first
  let ty := proposalRightInput qy ry.first
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [SplitterProposal.finisherMask] at h0
  simp only [SplitterProposal.finisherMask, ite_eq_right (show (1 : Fin 3) ≠ 0 by decide)] at h1
  simp only [SplitterProposal.finisherMask, ite_eq_right (show (2 : Fin 3) ≠ 0 by decide),
    ite_eq_right (show (2 : Fin 3) ≠ 1 by decide)] at h2
  have hLeft : firstLeft qx rx.first = firstLeft qy ry.first :=
    congrArg Subtype.val ((pairMask_bijective (by decide : (0 : Color) ≠ 1)).injective h0)
  have hTailLeft : rx.second.applyColors tx.val ∘ Fin.castAdd 8 =
      ry.second.applyColors ty.val ∘ Fin.castAdd 8 :=
    congrArg Subtype.val ((pairMask_bijective (by decide : (2 : Color) ≠ 3)).injective h1)
  have hTailRight : rx.second.applyColors tx.val ∘ Fin.natAdd (m := 8) 8 =
      ry.second.applyColors ty.val ∘ Fin.natAdd (m := 8) 8 :=
    congrArg Subtype.val ((pairMask_bijective (by decide : (4 : Color) ≠ 5)).injective h2)
  have ht : rx.second.applyColors tx.val = ry.second.applyColors ty.val :=
    (groups 8 8 Color).injective (Prod.ext hTailLeft hTailRight)
  have hRight : firstRight qx rx.first = firstRight qy ry.first := by
    change tx.val = ty.val
    apply (eval (colorSwap (C := Color)) (chosenSwaps refinedSplit16 w.second.word)).injective
    simpa only [Route.applyColors, rx, ry, CoarseProposal.lift_second_word] using ht
  have hq : rx.first.applyColors qx.val = ry.first.applyColors qy.val :=
    (groups 8 16 Color).injective (Prod.ext hLeft hRight)
  have hc : qx.val = qy.val := by
    apply (eval (colorSwap (C := Color)) (chosenSwaps split24 w.first.word)).injective
    simpa only [Route.applyColors, rx, ry, CoarseProposal.lift_first_word] using hq
  exact congrArg Prod.snd (firstGoodDomain.injective (Subtype.ext hc))


private noncomputable def CoarseProposal.finisherMasks (k : FirstGoodKey) (w : CoarseProposal k)
    (p : FirstGoodPalettes) : FourMask × FourMask × FourMask :=
  ((w.lift k p).finisherMask 0, (w.lift k p).finisherMask 1, (w.lift k p).finisherMask 2)

private noncomputable def CoarseProposal.finisherPalettePerm (k : FirstGoodKey) (w : CoarseProposal k) :
    FirstGoodPalettes ≃ FourMask × FourMask × FourMask := by
  refine Equiv.ofBijective (w.finisherMasks k) ?_
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro p q h
    apply w.finisherMasks_injective k
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg (fun x => x.2.1) h
    · exact congrArg (fun x => x.2.2) h
  · simp only [Fintype.card_prod, weightMask_card, Fintype.card_fin, show (8 : Nat).choose 4 = 70 by decide]
    decide

open Finset in
private theorem card_filter_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → Bool) :
    (univ.filter fun x => f (e x)).card = (univ.filter fun x => f x).card := by
  simp only [card_filter]
  exact Fintype.sum_equiv e (fun x => if f (e x) then 1 else 0)
    (fun x => if f x then 1 else 0) (fun _ => rfl)

open Finset in
/-- Exactly six input palettes fail each finisher's preferred decision,
regardless of the two verified coarse words. -/
theorem CoarseProposal.badSets_sixEach (k : FirstGoodKey) (w : CoarseProposal k) :
    StandardBadSets.sixEach (w.badSets k) := by
  let e := w.finisherPalettePerm k
  let bs := w.badSets k
  let masks (g : Fin 3) := univ.filter (fun x : FourMask => (badPaletteMasks g).contains x.val.toNat)
  have hc (g : Fin 3) : (masks g).card = 6 := badPaletteMasks_count g
  have h0 :
      bs.first ×ˢ ((univ : Finset (Fin paletteSize)) ×ˢ (univ : Finset (Fin paletteSize))) =
        (univ.filter fun p : FirstGoodPalettes => (badPaletteMasks 0).contains (e p).1.val.toNat) := by
    ext p
    simpa only [bs, e, CoarseProposal.finisherPalettePerm, Equiv.ofBijective_apply,
      CoarseProposal.finisherMasks, mem_product, mem_filter, mem_univ, and_true, true_and]
      using w.mem_bad_first_iff p
  have h1 :
      (univ : Finset (Fin paletteSize)) ×ˢ (bs.left ×ˢ (univ : Finset (Fin paletteSize))) =
        (univ.filter fun p : FirstGoodPalettes => (badPaletteMasks 1).contains (e p).2.1.val.toNat) := by
    ext p
    simpa only [bs, e, CoarseProposal.finisherPalettePerm, Equiv.ofBijective_apply,
      CoarseProposal.finisherMasks, mem_product, mem_filter, mem_univ, and_true, true_and]
      using w.mem_bad_left_iff p
  have h2 :
      (univ : Finset (Fin paletteSize)) ×ˢ ((univ : Finset (Fin paletteSize)) ×ˢ bs.right) =
        (univ.filter fun p : FirstGoodPalettes => (badPaletteMasks 2).contains (e p).2.2.val.toNat) := by
    ext p
    simpa only [bs, e, CoarseProposal.finisherPalettePerm, Equiv.ofBijective_apply,
      CoarseProposal.finisherMasks, mem_product, mem_filter, mem_univ, and_true, true_and]
      using w.mem_bad_right_iff p
  have e0 := (congrArg Finset.card h0).trans (card_filter_equiv e fun x => (badPaletteMasks 0).contains x.1.val.toNat)
  have e1 := (congrArg Finset.card h1).trans (card_filter_equiv e fun x => (badPaletteMasks 1).contains x.2.1.val.toNat)
  have e2 := (congrArg Finset.card h2).trans (card_filter_equiv e fun x => (badPaletteMasks 2).contains x.2.2.val.toNat)
  have m0 : (univ.filter fun x : FourMask × FourMask × FourMask => (badPaletteMasks 0).contains x.1.val.toNat) =
      masks 0 ×ˢ (univ ×ˢ univ) := by ext p; simp [masks]
  have m1 : (univ.filter fun x : FourMask × FourMask × FourMask => (badPaletteMasks 1).contains x.2.1.val.toNat) =
      univ ×ˢ (masks 1 ×ˢ univ) := by ext p; simp [masks]
  have m2 : (univ.filter fun x : FourMask × FourMask × FourMask => (badPaletteMasks 2).contains x.2.2.val.toNat) =
      univ ×ˢ (univ ×ˢ masks 2) := by ext p; simp [masks]
  rw [m0] at e0
  rw [m1] at e1
  rw [m2] at e2
  have hp : Fintype.card (Fin paletteSize) = 70 := by rw [Fintype.card_fin]; rfl
  have hm : Fintype.card FourMask = 70 := by rw [weightMask_card]; decide
  simp only [card_product, card_univ, hp, hm, hc] at e0 e1 e2
  change bs.first.card = 6 ∧ bs.left.card = 6 ∧ bs.right.card = 6
  exact ⟨by omega, by omega, by omega⟩


/-- The frequencies can be bounded by a numerical census over the coarse keys. -/
theorem coarseFirstGoodPolicy_count_le (a b : (k : FirstGoodKey) → CoarseProposal k) (s : FirstGoodStage) :
    (Finset.univ.filter (fun q => ((coarseFirstGoodPolicy a b).word q)[s.index]?.getD false ^^ s.flip)).card ≤
      ∑ k : FirstGoodKey, rectangleCountUpper ((a k).badSets k) ((b k).badSets k) ((a k).decision (b k) s) := by
  rw [coarseFirstGoodPolicy_count]
  apply Finset.sum_le_sum
  intro k _
  exact rectangleCount_le_upper _ _ ((a k).badSets_sixEach k) ((b k).badSets_sixEach k) _


/-- The seven splitter rates can be bounded without either tail overlap.
The other three rates still count the corresponding finisher overlap. -/
theorem coarseFirstGoodPolicy_count_le_marginal
    (a b : (k : FirstGoodKey) → CoarseProposal k) (s : FirstGoodStage) :
    (Finset.univ.filter (fun q => ((coarseFirstGoodPolicy a b).word q)[s.index]?.getD false ^^ s.flip)).card ≤
      ∑ k : FirstGoodKey, marginalRectangleCount ((a k).badSets k) ((b k).badSets k) ((a k).decision (b k) s) := by
  rw [coarseFirstGoodPolicy_count]
  apply Finset.sum_le_sum
  intro k _
  exact rectangleCount_le_marginal _ _ ((a k).badSets_sixEach k) ((b k).badSets_sixEach k) _

end Rubik.Cube.Slotnet61.Lookahead
