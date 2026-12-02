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

private def preferredFinisher (g : Fin 3) (x : FourMask) : Route (finish g) x.val 15#8 :=
  ((rankedRoutes 15#8 1 (finish g) [if g = 0 then -1 else 1] x.val).head?).getD
    (Route.greedy _ _ _ (routes_of_binaryReachable_eq (finishChecked g) x.property))

private theorem preferredFinisher_sorts (g : Fin 3) {a b : Color} (hab : a ≠ b)
    (q : PairColoring a b) :
    evalOptions (colorStages (finish g)) (preferredFinisher g (pairMask hab q)).word q.val =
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
    ((colorStages (finish 1)).map (fun t b => onLeft (m := 8) (t b)) ++
    ((colorStages (finish 2)).map (fun t b => onRight (n := 8) (t b))))

private theorem proposal_stages :
    colorStages refinedOptions = colorStages split24 ++
      ((colorStages (finish 0)).map (fun t b => onLeft (m := 16) (t b)) ++
        (refinedTailStages.map (fun t b => onRight (n := 8) (t b)))) := by
  rw [packetStages_color]
  change colorStages (split24 ++ (finish 0).map (liftOptions (Fin.castAdd 16))) ++
    (colorStages (refinedSplit16 ++ (finish 1).map (liftOptions (Fin.castAdd 8)) ++
      (finish 2).map (liftOptions (Fin.natAdd 8)))).map _ = _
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
  let X := colorStages (finish 0)
  let Y := colorStages (finish 1)
  let Z := colorStages (finish 2)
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

end Rubik.Cube.Slotnet61.Lookahead
