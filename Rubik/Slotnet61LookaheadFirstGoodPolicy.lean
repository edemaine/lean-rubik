module

public import Rubik.Slotnet61LookaheadFirstGoodPrefix
public import Rubik.Slotnet61LookaheadTable
import Mathlib.Tactic

/-! The constructive two-finalist route. Coarse scores nominate two splitters.
The three finisher palettes then decide whether to switch to the second route. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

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

end Rubik.Cube.Slotnet61.Lookahead
