module

public import Rubik.Slotnet61LookaheadRoutes
public import Rubik.Slotnet61Plan
import Mathlib.Tactic

/-! A splitter compares candidate paths by including the cost of finishing
the groups they produce. The proof separates correctness from the cost check. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

def Route.applyColors {n : ℕ} {stages : List (SwapOptions n)} {input target : BitVec n}
    (r : Route stages input target) (q : Fin n → Color) : Fin n → Color :=
  eval colorSwap (chosenSwaps stages r.word) q

theorem Route.applyColors_reorders {n : ℕ} {stages : List (SwapOptions n)} {input target : BitVec n}
    (r : Route stages input target) {q t : Fin n → Color} (h : Reorders t q) :
    Reorders t (r.applyColors q) :=
  h.trans ⟨_, colorSwap_word _ _⟩

theorem Route.pack_applyColors {n : ℕ} {stages : List (SwapOptions n)} {input target : BitVec n}
    (r : Route stages input target) (flag : Color → Bool) (q : Fin n → Color)
    (h : pack (flag ∘ q) = input) : pack (flag ∘ r.applyColors q) = target := by
  unfold Route.applyColors
  rw [packing_commutes, h]
  exact r.routes

private theorem flag_eq_of_pack {n : ℕ} (f g : Fin n → Bool) (h : pack f = pack g) : f = g := by
  funext i
  simpa only [getLsbD_pack] using congrArg (fun x : BitVec n => x.getLsbD i.val) h

def firstLeft (q : BalancedColoring) (r : Route split24 (firstInput q).val 255#24) : Fin 8 → Color :=
  r.applyColors q.val ∘ Fin.castAdd 16

def firstRight (q : BalancedColoring) (r : Route split24 (firstInput q).val 255#24) : Fin 16 → Color :=
  r.applyColors q.val ∘ Fin.natAdd 8

theorem firstSplit_reorders (q : BalancedColoring) (r : Route split24 (firstInput q).val 255#24) :
    Reorders (pairTarget 0 1) (firstLeft q r) ∧ Reorders tailTarget (firstRight q r) := by
  apply (r.applyColors_reorders q.property).restrict firstFlag
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · apply flag_eq_of_pack
    exact (r.pack_applyColors firstFlag q.val rfl).trans (by decide)

abbrev RightColoring := {q : Fin 16 → Color // Reorders tailTarget q}

def secondMask (q : RightColoring) : EightMask 16 :=
  ⟨pack (secondFlag ∘ q.val), by
    rw [q.property.cpop_pack secondFlag]
    decide⟩

def secondLeft (q : RightColoring) (r : Route split16 (secondMask q).val 255#16) : Fin 8 → Color :=
  r.applyColors q.val ∘ Fin.castAdd 8

def secondRight (q : RightColoring) (r : Route split16 (secondMask q).val 255#16) : Fin 8 → Color :=
  r.applyColors q.val ∘ Fin.natAdd 8

theorem secondSplit_reorders (q : RightColoring) (r : Route split16 (secondMask q).val 255#16) :
    Reorders (pairTarget 2 3) (secondLeft q r) ∧ Reorders (pairTarget 4 5) (secondRight q r) := by
  apply (r.applyColors_reorders q.property).restrict secondFlag
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · apply flag_eq_of_pack
    exact (r.pack_applyColors secondFlag q.val rfl).trans (by decide)

noncomputable def finishFirstAfter (q : BalancedColoring)
    (r : Route split24 (firstInput q).val 255#24) : List Bool :=
  (finisher 0 (pairMask (by decide)
    (⟨firstLeft q r, (firstSplit_reorders q r).1⟩ : PairColoring 0 1))).word

noncomputable def finishSecondAfter (q : RightColoring)
    (r : Route split16 (secondMask q).val 255#16) : List Bool :=
  (finisher 1 (pairMask (by decide)
    (⟨secondLeft q r, (secondSplit_reorders q r).1⟩ : PairColoring 2 3))).word

noncomputable def finishThirdAfter (q : RightColoring)
    (r : Route split16 (secondMask q).val 255#16) : List Bool :=
  (finisher 2 (pairMask (by decide)
    (⟨secondRight q r, (secondSplit_reorders q r).2⟩ : PairColoring 4 5))).word

noncomputable def firstRouteAt (x : EightMask 24) (q : BalancedColoring) (h : firstInput q = x) :
    Route split24 x.val 255#24 :=
  select (fun r => score firstWeights r.word +
    score (finisherWeights 0) (finishFirstAfter q (h.symm ▸ r)))
    (firstCandidates x)
    ⟨split24ChoiceWord x, split24ChoiceWord_length _, split24ChoiceWord_routes _⟩

noncomputable def firstRoute (q : BalancedColoring) : Route split24 (firstInput q).val 255#24 :=
  firstRouteAt (firstInput q) q rfl

noncomputable def rightInput (q : BalancedColoring) : RightColoring :=
  ⟨firstRight q (firstRoute q), (firstSplit_reorders q (firstRoute q)).2⟩

noncomputable def secondRoute (q : RightColoring) : Route split16 (secondMask q).val 255#16 :=
  select (fun r => score secondWeights r.word + score (finisherWeights 1) (finishSecondAfter q r) +
    score (finisherWeights 2) (finishThirdAfter q r)) (secondCandidates (secondMask q))
    ⟨split16ChoiceWord (secondMask q), split16ChoiceWord_length _, split16ChoiceWord_routes _⟩

noncomputable def routeWord (q : BalancedColoring) : List Bool :=
  let f := firstRoute q
  let tail := rightInput q
  let s := secondRoute tail
  f.word ++ finishFirstAfter q f ++ (s.word ++ finishSecondAfter tail s ++ finishThirdAfter tail s)

private theorem finish_length (g : Fin 3) : (finish g).length = 7 := by
  fin_cases g <;> decide

private theorem finisher_length (g : Fin 3) (x : FourMask) :
    (finisher g x).word.length = 7 :=
  (finisher g x).length_eq.trans (finish_length g)

theorem routeWord_length (q : BalancedColoring) : (routeWord q).length = 61 := by
  unfold routeWord finishFirstAfter finishSecondAfter finishThirdAfter
  dsimp only
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    (firstRoute q).length_eq, (secondRoute (rightInput q)).length_eq]
  simp only [finisher_length]
  decide

private theorem finisher_sorts (g : Fin 3) {a b : Color} (hab : a ≠ b) (q : PairColoring a b) :
    evalOptions (colorStages (finish g)) (finisher g (pairMask hab q)).word q.val =
      pairTarget a b := by
  rw [evalOptions_colorStages]
  exact sort_pair_of_mask hab q _ (finisher g (pairMask hab q)).routes

private theorem applyColors_eq {n : ℕ} {ts : List (SwapOptions n)} {x y : BitVec n}
    (r : Route ts x y) (q : Fin n → Color) :
    evalOptions (colorStages ts) r.word q = r.applyColors q := by
  rw [evalOptions_colorStages]
  rfl

theorem routeWord_sorts (q : BalancedColoring) :
    evalOptions stages (routeWord q) q.val = orbitTarget := by
  let f := firstRoute q
  let r := rightInput q
  let s := secondRoute r
  let a := finishFirstAfter q f
  let b := finishSecondAfter r s
  let c := finishThirdAfter r s
  let X := colorStages (finish 0)
  let Y := colorStages (finish 1)
  let Z := colorStages (finish 2)
  have hA : evalOptions X a (firstLeft q f) = pairTarget 0 1 :=
    finisher_sorts 0 (by decide) ⟨_, (firstSplit_reorders q f).1⟩
  have hB : evalOptions Y b (secondLeft r s) = pairTarget 2 3 :=
    finisher_sorts 1 (by decide) ⟨_, (secondSplit_reorders r s).1⟩
  have hC : evalOptions Z c (secondRight r s) = pairTarget 4 5 :=
    finisher_sorts 2 (by decide) ⟨_, (secondSplit_reorders r s).2⟩
  have hla : a.length = X.length := by
    simp only [a, X, finishFirstAfter, colorStages, List.length_map, finisher_length, finish_length]
  have hlb : b.length = Y.length := by
    simp only [b, Y, finishSecondAfter, colorStages, List.length_map, finisher_length, finish_length]
  have hlf : f.word.length = (colorStages split24).length := by
    simpa only [colorStages, List.length_map] using f.length_eq
  have hls : s.word.length = (colorStages split16).length := by
    simpa only [colorStages, List.length_map] using s.length_eq
  have hpa : (f.word ++ a).length =
      (colorStages split24 ++ X.map (fun t b => onLeft (m := 16) (t b))).length := by
    simp only [List.length_append, List.length_map, hlf, hla]
  have hpb : (s.word ++ b).length =
      (colorStages split16 ++ Y.map (fun t b => onLeft (m := 8) (t b))).length := by
    simp only [List.length_append, List.length_map, hls, hlb]
  have htail : evalOptions tail (s.word ++ b ++ c) r.val = tailTarget := by
    change evalOptions (colorStages split16 ++ Y.map (fun t b => onLeft (m := 8) (t b)) ++
      Z.map (fun t b => onRight (n := 8) (t b))) (s.word ++ b ++ c) r.val = _
    rw [evalOptions_append _ _ _ _ hpb, evalOptions_append _ _ _ _ hls,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, applyColors_eq,
      ← (groups 8 8 Color).symm_apply_apply (s.applyColors r.val)]
    rw [evalOptions_left, show ((groups 8 8 Color) (s.applyColors r.val)).1 = secondLeft r s from rfl,
      hB, evalOptions_right,
      show ((groups 8 8 Color) (s.applyColors r.val)).2 = secondRight r s from rfl, hC]
    rfl
  change evalOptions (colorStages split24 ++ X.map (fun t b => onLeft (m := 16) (t b)) ++
    tail.map (fun t b => onRight (n := 8) (t b))) (f.word ++ a ++ (s.word ++ b ++ c)) q.val = _
  rw [evalOptions_append _ _ _ _ hpa, evalOptions_append _ _ _ _ hlf,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, applyColors_eq,
    ← (groups 8 16 Color).symm_apply_apply (f.applyColors q.val)]
  rw [evalOptions_left, show ((groups 8 16 Color) (f.applyColors q.val)).1 = firstLeft q f from rfl,
    hA, evalOptions_right, show ((groups 8 16 Color) (f.applyColors q.val)).2 = r.val from rfl, htail]
  rfl

end Rubik.Cube.Slotnet61.Lookahead
