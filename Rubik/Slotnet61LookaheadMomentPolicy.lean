module

public import Rubik.Slotnet61LookaheadJoint
public import Rubik.Slotnet61LookaheadFirstGoodPolicy
public import Rubik.Slotnet61LookaheadMomentBounds
public import Rubik.Slotnet61LookaheadMomentTarget
public import Rubik.PackedPlaneCounts
import all Rubik.Slotnet61LookaheadFirstGoodPolicy
import all Rubik.Slotnet61LookaheadIndex
import all Rubik.Slotnet61LookaheadCoordinates
import all Rubik.Slotnet61LookaheadJoint
import Mathlib.Tactic

/-! Connect the scalar objective to the policy's branch counts. The first
route can inspect the first palette and both coarse masks. The two tail
palettes are transported bijectively by the selected route. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset
open PackedDigits
open Network TwoOptionNetwork PackedChoose

/-- The atlas for the second phase is indexed by the two palettes and the
coarse mask, in that order. Summing packed blocks eliminates one palette. -/
theorem planeCount_tail_left_palette (p : JointTable) (stage : Nat)
    (left : Fin paletteSize) (x : CoarseTail) :
    planeCount x.val (countBlocks coarseSecondSize paletteSize ((p.second left)[stage]?.getD 0)) =
      ∑ right : Fin paletteSize, if
        packetEvent p.second stage false (reorderSecond.symm (x, left, right)) then 1 else 0 := by
  rw [planeCount_countBlocks _ _ _ _ x.isLt, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro right _
  have hi : (secondLanes (right, x)).val = coarseSecondSize * right.val + x.val := by
    change x.val + coarseSecondSize * right.val = _
    exact Nat.add_comm _ _
  change (((p.second left)[stage]?.getD 0).testBit
      (coarseSecondSize * right.val + x.val)).toNat =
    if ((p.second left)[stage]?.getD 0).testBit (secondLanes (right, x)).val ^^ false then 1 else 0
  rw [hi, Bool.xor_false]
  cases ((p.second left)[stage]?.getD 0).testBit (coarseSecondSize * right.val + x.val) <;> rfl

/-- Summing both palette dimensions gives the branch count conditional on
one coarse tail mask. This can be checked by parallel packed-lane sums. -/
theorem planeCount_tail (p : JointTable) (stage : Nat) (x : CoarseTail) :
    planeCount x.val (sumPlaneCounts (List.ofFn fun left : Fin paletteSize =>
      countBlocks coarseSecondSize paletteSize ((p.second left)[stage]?.getD 0))) =
        p.tailCount stage false x := by
  rw [planeCount_sumPlaneCounts, List.map_ofFn, List.sum_ofFn, JointTable.tailCount,
    card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun left _ => planeCount_tail_left_palette p stage left x

private theorem filter_fiber_count {A B : Type*} [Fintype A] [Fintype B] (test : A → Bool) :
    (univ.filter fun k : A × B => test k.1).card =
      ∑ k : A, if test k then Fintype.card B else 0 := by
  rw [card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  split <;> simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, Nat.mul_zero]

/-- Sum the event on the remaining palette fiber after choosing the first
route. A first-phase bit is constant throughout that fiber. -/
theorem JointTable.count_branch_by_key (p : JointTable) (i : Fin 61) (flip : Bool) :
    (univ.filter fun q => bitAt p.policy q (refinedStageAt i) ^^ flip).card =
      ∑ k : JointKey, if i.val < 31 then
        if p.firstEvent i.val flip k then Fintype.card TailPalettes else 0
      else p.tailCount (i.val - 31) flip (p.nextMask k) := by
  by_cases hi : i.val < 31
  · simp only [ite_eq_left hi]
    let event (k : JointKey × TailPalettes) := p.firstEvent i.val flip k.1
    have h (q : BalancedColoring) :
        (bitAt p.policy q (refinedStageAt i) ^^ flip) = event (p.pairedDomain q) := by
      simp only [bitAt, refinedStageNumber_refinedStageAt, JointTable.policy,
        JointTable.policyWord, event, JointTable.firstEvent]
      rw [List.getElem?_append_left (hi.trans_eq (p.first (p.pairedDomain q).1).length_eq.symm)]
    simp only [h]
    rw [filter_card_equiv p.pairedDomain event]
    exact filter_fiber_count (B := TailPalettes) (p.firstEvent i.val flip)
  · simp only [ite_eq_right hi]
    let event (k : JointKey × TailPalettes) := packetEvent p.second (i.val - 31) flip
      (reorderSecond.symm (p.nextMask k.1, k.2))
    have h (q : BalancedColoring) :
        (bitAt p.policy q (refinedStageAt i) ^^ flip) = event (p.pairedDomain q) := by
      simp only [bitAt, refinedStageNumber_refinedStageAt, JointTable.policy, JointTable.policyWord]
      rw [List.getElem?_append_right ((p.first (p.pairedDomain q).1).length_eq.trans_le
        (Nat.le_of_not_gt hi)), (p.first (p.pairedDomain q).1).length_eq]
      exact congrArg (fun b => b ^^ flip) (laneWord_bit _ _ _)
    simp only [h]
    rw [filter_card_equiv p.pairedDomain event, card_filter, Fintype.sum_prod_type]
    change (∑ k : JointKey, ∑ a : TailPalettes, if event (k, a) then 1 else 0) = _
    simp only [event, ← card_filter, JointTable.tailCount]

/-- A candidate's contribution to the weighted count. Its suffix cost uses
only the output mask, since the two residual palettes range uniformly. -/
noncomputable def routeCost (second : Fin paletteSize → List Nat)
    (k : JointKey) (r : FirstRoute k.1) : Nat :=
  ∑ i : Fin 61, let flip := (momentEncoding i).complement
    (momentEncoding i).slope *
      (if i.val < 31 then
        if r.firstWord[i.val]?.getD false ^^ flip then Fintype.card TailPalettes else 0
      else
        (univ.filter fun a : TailPalettes => packetEvent second (i.val - 31) flip
          (reorderSecond.symm (tailOrdinal (r.remaining (tailReference k.2)), a))).card)

private theorem sum_moment_prices (first : Nat → Bool) (tail : Nat → Bool → Nat) :
    (∑ i : Fin 61, let e := momentEncoding i
      e.slope * (if i.val < 31 then
        if first i.val ^^ e.complement then 4900 else 0
      else tail (i.val - 31) e.complement)) =
      4900 * (110159 * (first 0).toNat + 60899 * (!first 1).toNat +
        1091 * (first 2).toNat + 75000 * (!first 24).toNat) +
        (59135 * tail 0 false + 43286 * tail 1 false + 22908 * tail 2 false +
          29517 * tail 3 true + 5188 * tail 4 false + 12560 * tail 5 true +
          50515 * tail 16 false + 52292 * tail 23 false) := by
  let support : Finset (Fin 61) := {0, 1, 2, 24, 31, 32, 33, 34, 35, 36, 47, 54}
  have zero : ∀ i : Fin 61, i ∉ support → (momentEncoding i).slope = 0 := by decide +kernel
  rw [← sum_subset (subset_univ support) (fun i _ hi => by dsimp only; rw [zero i hi, zero_mul])]
  simp only [support]
  norm_num [Finset.sum_insert, momentEncoding, Bool.xor_false, Bool.xor_true]
  cases first 0 <;> cases first 1 <;> cases first 2 <;> cases first 24 <;>
    simp <;> ring

/-- Only four first-route decisions enter the weighted numerator.
The suffix contributions are the eight checked conditional branch counts. -/
theorem routeCost_eq_first_suffix_prices (second : Fin paletteSize → List Nat)
    (k : JointKey) (route : FirstRoute k.1) :
    let first (i : Nat) := (route.firstWord[i]?).getD false
    let output := tailOrdinal (route.remaining (tailReference k.2))
    let tail (j : Nat) (flip : Bool) := (univ.filter fun a : TailPalettes =>
      packetEvent second j flip (reorderSecond.symm (output, a))).card
    routeCost second k route =
      4900 * (110159 * (first 0).toNat + 60899 * (!first 1).toNat +
        1091 * (first 2).toNat + 75000 * (!first 24).toNat) +
        (59135 * tail 0 false + 43286 * tail 1 false + 22908 * tail 2 false +
          29517 * tail 3 true + 5188 * tail 4 false + 12560 * tail 5 true +
          50515 * tail 16 false + 52292 * tail 23 false) := by
  let first (i : Nat) := (route.firstWord[i]?).getD false
  let output := tailOrdinal (route.remaining (tailReference k.2))
  let tail (j : Nat) (flip : Bool) := (univ.filter fun a : TailPalettes =>
    packetEvent second j flip (reorderSecond.symm (output, a))).card
  have card : Fintype.card TailPalettes = 4900 := by
    rw [Fintype.card_prod, Fintype.card_fin]
    rfl
  refine Eq.trans ?_ (sum_moment_prices first tail)
  rw [routeCost]
  apply sum_congr rfl
  intro i _
  simp only [first, tail, output, card]


theorem JointTable.momentWeightedCount_eq (p : JointTable) :
    momentWeightedCount p.policy = ∑ k : JointKey, routeCost p.second k (p.first k) := by
  unfold momentWeightedCount
  simp only [routeCost]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, momentBranchCount, p.count_branch_by_key]
  rfl

private def zeroTail : CoarseTail := ⟨0, by decide⟩

private def finishFirstPrefix (q : BalancedColoring) (f : Route refinedSplit24 (firstInput q).val 255#24) :
    List Bool := (preferredFinisher 0 (pairMask (by decide : (0 : Color) ≠ 1)
      ⟨firstLeft q f, (firstSplit_reorders q f).1⟩)).word

private theorem finishFirstPrefix_length (q : BalancedColoring)
    (f : Route refinedSplit24 (firstInput q).val 255#24) :
    (f.word ++ finishFirstPrefix q f).length = 31 := by
  simp only [List.length_append, f.length_eq, finishFirstPrefix, finisher_length]
  decide

private theorem finishFirstPrefix_codes (q : BalancedColoring)
    (f : Route refinedSplit24 (firstInput q).val 255#24) :
    firstCode ∘ eval colorSwap (chosenSwaps firstPacketStages (f.word ++ finishFirstPrefix q f)) q.val =
      firstPacketTarget := by
  let a := finishFirstPrefix q f
  let r := proposalRightInput q f
  have ha : evalOptions (colorStages (refinedFinish 0)) a (firstLeft q f) = pairTarget 0 1 :=
    preferredFinisher_sorts 0 (by decide) ⟨_, (firstSplit_reorders q f).1⟩
  have hlf : f.word.length = (colorStages refinedSplit24).length := by
    simpa only [colorStages, List.length_map] using f.length_eq
  have he : eval colorSwap (chosenSwaps firstPacketStages (f.word ++ a)) q.val =
      @Fin.addCases 8 16 (fun _ => Color) (pairTarget 0 1) r.val := by
    rw [← evalOptions_colorStages]
    change evalOptions (colorStages (refinedSplit24 ++ (refinedFinish 0).map (liftOptions (Fin.castAdd 16)))) _ _ = _
    rw [colorStages_append, colorStages_lift_left, evalOptions_append _ _ _ _ hlf,
      Equiv.Perm.mul_apply, splitter_eval, ← (groups 8 16 Color).symm_apply_apply (f.applyColors q.val)]
    rw [evalOptions_left, show ((groups 8 16 Color) (f.applyColors q.val)).1 = firstLeft q f from rfl,
      ha, show ((groups 8 16 Color) (f.applyColors q.val)).2 = r.val from rfl]
    rfl
  change firstCode ∘ eval colorSwap (chosenSwaps firstPacketStages (f.word ++ a)) q.val = _
  rw [he]
  funext i
  refine @Fin.addCases 8 16 (fun j =>
    (firstCode ∘ @Fin.addCases 8 16 (fun _ => Color) (pairTarget 0 1) r.val) j =
      firstPacketTarget j) ?_ ?_ i
  · intro j
    fin_cases j <;> rfl
  · intro b
    simp only [Function.comp_apply, Fin.addCases_right, firstCode_tail, firstPacketTarget]
    have h (c : ℕ) (hc : c ≤ 8) : ¬ (Fin.natAdd 8 b).val < c := by
      change ¬ 8 + b.val < c
      omega
    rw [ite_eq_right (h 4 (by decide)), ite_eq_right (h 8 (by decide))]

/-- Finish the first palette of a splitter route. The word is valid on
every right coloring with the same first key. -/
noncomputable def FirstRoute.ofSplitter (k : FirstKey)
    (route : Route refinedSplit24 (unrankBits 24 8 k.2.val) 255#24) : FirstRoute k := by
  let q := firstDomain (k, tailReference zeroTail)
  have hq : (firstInput q).val = unrankBits 24 8 k.2.val :=
    firstGoodDomain_firstMask (k.2, zeroTail) (k.1, zeroPalette, zeroPalette)
  let f : Route refinedSplit24 (firstInput q).val 255#24 :=
    ⟨route.word, route.length_eq, hq.symm ▸ route.routes⟩
  refine ⟨f.word ++ finishFirstPrefix q f, finishFirstPrefix_length q f, ?_⟩
  intro t
  rw [← eval_flags, ← inputFirstCode_eq k t, inputFirstCode_eq k (tailReference zeroTail),
    eval_flags]
  exact finishFirstPrefix_codes q f

private theorem firstRoute_nonempty (key : FirstKey) : Nonempty (FirstRoute key) := by
  let x := unrankBits 24 8 key.2.val
  let q := firstDomain (key, tailReference zeroTail)
  have hw : x.cpop.toNat = 8 := by
    have hh : (firstInput q).val = x :=
      firstGoodDomain_firstMask (key.2, zeroTail) (key.1, zeroPalette, zeroPalette)
    rw [← hh]
    exact (firstInput q).property
  exact ⟨FirstRoute.ofSplitter key (Route.greedy _ _ _
    (routes_of_binaryReachable_eq refinedSplit24_coverage hw))⟩

private theorem exists_min_routeCost (second : Fin paletteSize → List Nat) (k : JointKey) :
    ∃ r : FirstRoute k.1, ∀ s, routeCost second k r ≤ routeCost second k s := by
  classical
  obtain ⟨f⟩ := firstRoute_nonempty k.1
  have h : ∃ n, ∃ r : FirstRoute k.1, routeCost second k r = n := ⟨_, f, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec h
  refine ⟨r, fun s => ?_⟩
  rw [hr]
  exact Nat.find_min' h ⟨s, rfl⟩

/-- The least-cost first word for each joint key and a fixed, checked
suffix table. Upper bounds may use any subset of valid first words. -/
noncomputable def momentJointTable (second : Fin paletteSize → List Nat)
    (checked : ∀ j, secondPacketCheck j.val (second j) = true) : JointTable where
  first k := (exists_min_routeCost second k).choose
  second := second
  second_ok j := SecondPacketValid.ofCheck (checked j)

theorem momentJointTable_cost_le (second : Fin paletteSize → List Nat)
    (checked : ∀ j, secondPacketCheck j.val (second j) = true)
    (candidate : (k : JointKey) → FirstRoute k.1) :
    momentWeightedCount (momentJointTable second checked).policy ≤
      ∑ k : JointKey, routeCost second k (candidate k) := by
  rw [JointTable.momentWeightedCount_eq]
  apply sum_le_sum
  intro k _
  exact (exists_min_routeCost second k).choose_spec (candidate k)

/-- Use the lower rank to represent a pair of complementary tail masks. -/
def complementTailPairing : Fin 6435 × Bool ≃ CoarseTail where
  toFun r := if r.2 then ⟨12869 - r.1.val, by change _ < 12870; omega⟩
    else ⟨r.1.val, by change _ < 12870; omega⟩
  invFun y := if h : y.val < 6435 then (⟨y.val, h⟩, false)
    else (⟨12869 - y.val, by have hy : y.val < 12870 := y.isLt; omega⟩, true)
  left_inv := by
    rintro ⟨i, b⟩
    have small := i.isLt
    cases b
    · simp [small]
    · have big : ¬12869 - i.val < 6435 := by omega
      simp [big]
      apply Fin.ext
      simp
      omega
  right_inv := by
    intro y
    by_cases h : y.val < 6435
    · simp [h]
    · simp [h]
      apply Fin.ext
      simp
      have hy : y.val < 12870 := y.isLt
      omega


theorem complementTailPairing_unrank (r : Fin 6435) :
    (unrankBits 16 8 (complementTailPairing (r, true)).val).toNat =
      65535 - (unrankBits 16 8 (complementTailPairing (r, false)).val).toNat := by
  have size : (16 : Nat).choose 8 = 12870 := by decide
  have small : r.val < (16 : Nat).choose 8 := size ▸ (r.isLt.trans (by decide : 6435 < 12870))
  have result := unrankBits_complement (n := 16) (k := 8) (by decide) ⟨r.val, small⟩
  change (unrankBits 16 8 (12869 - r.val)).toNat = 65535 - (unrankBits 16 8 r.val).toNat
  change (unrankBits 16 8 ((16 : Nat).choose 8 - 1 - r.val)).toNat =
    2 ^ 16 - 1 - (unrankBits 16 8 r.val).toNat at result
  rw [size] at result
  exact result

private theorem tailReference_bitvec (x : CoarseTail) :
    pack (secondFlag ∘ (tailReference x).val) = unrankBits 16 8 x.val :=
  tailDomain_pack x _

private theorem tailReference_complement (r : Fin 6435) :
    pack (secondFlag ∘ (tailReference (complementTailPairing (r, true))).val) =
      ~~~ pack (secondFlag ∘ (tailReference (complementTailPairing (r, false))).val) := by
  rw [tailReference_bitvec, tailReference_bitvec]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not]
  exact complementTailPairing_unrank r

/-- The same first route sends complementary tail masks to complementary
tail masks. This permits a single offer to be priced on both inputs. -/
theorem FirstRoute.remaining_complement {key : FirstKey} (route : FirstRoute key) (r : Fin 6435) :
    pack (secondFlag ∘ (route.remaining (tailReference (complementTailPairing (r, true)))).val) =
      ~~~ pack (secondFlag ∘ (route.remaining (tailReference (complementTailPairing (r, false)))).val) := by
  obtain ⟨e, action⟩ := route.permuteRemaining
  rw [action, action]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j : Fin 16 := ⟨i, hi⟩
  have ref := congrArg (fun b : BitVec 16 => b.getLsbD (e j).val) (tailReference_complement r)
  simp only [getLsbD_pack, BitVec.getLsbD_not, (e j).isLt, decide_true, Bool.true_and] at ref
  change (pack (secondFlag ∘ (permuteRight e (tailReference
      (complementTailPairing (r, true)))).val)).getLsbD j.val =
    (~~~ pack (secondFlag ∘ (permuteRight e (tailReference
      (complementTailPairing (r, false)))).val)).getLsbD j.val
  simp only [getLsbD_pack, BitVec.getLsbD_not, j.isLt, decide_true, Bool.true_and]
  exact ref


/-- Sum the costs in first-mask, tail-fiber, and palette order. -/
theorem JointTable.momentWeightedCount_eq_tailFibers {T B : Type*} [Fintype T] [Fintype B]
    (table : JointTable) (tailFibers : T × B ≃ CoarseTail) :
    momentWeightedCount table.policy =
      ∑ x : Fin firstPacketSize, ∑ y : T, ∑ p : Fin paletteSize, ∑ b : B,
        routeCost table.second ((p, x), tailFibers (y, b)) (table.first ((p, x), tailFibers (y, b))) := by
  let firstCost (k : FirstKey) (tail : CoarseTail) :=
    routeCost table.second (k, tail) (table.first (k, tail))
  rw [JointTable.momentWeightedCount_eq, Fintype.sum_prod_type]
  change (∑ k : FirstKey, ∑ y : CoarseTail, firstCost k y) = _
  have split (k : FirstKey) : (∑ y : CoarseTail, firstCost k y) =
      ∑ v : T × B, firstCost k (tailFibers v) :=
    Fintype.sum_equiv tailFibers.symm _ _ (fun y => by simp)
  simp only [split, Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

set_option maxRecDepth 8192 in
/-- Bound the weighted policy cost by screening the first palettes with a
sequence of successively more expensive offers. A single route can pay for a
whole fiber of tail masks, such as a complementary pair. -/
theorem momentJointTable_count_le_screened_offers {T B : Type*} [Fintype T] [Fintype B]
    (tailFibers : T × B ≃ CoarseTail)
    (second : Fin paletteSize → List Nat)
    (checked : ∀ j, secondPacketCheck j.val (second j) = true)
    (price : Fin firstPacketSize → T → Nat → Nat)
    (remaining : Fin firstPacketSize → T → Nat → Finset (Fin paletteSize))
    (n : Fin firstPacketSize → T → Nat)
    (initial : ∀ x y, remaining x y 0 = univ)
    (nested : ∀ x y i, i < n x y → remaining x y (i + 1) ⊆ remaining x y i)
    (increasing : ∀ x y i, i < n x y → price x y i ≤ price x y (i + 1))
    (accepted : ∀ x y i, i < n x y → ∀ p ∈ remaining x y i, p ∉ remaining x y (i + 1) →
      ∃ route : FirstRoute (p, x),
        (∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route) ≤ price x y i)
    (fallback : ∀ x y p, p ∈ remaining x y (n x y) →
      ∃ route : FirstRoute (p, x),
        (∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route) ≤ price x y (n x y))
    (missedCap : Fin firstPacketSize → T → Nat → Nat)
    (cap_sound : ∀ x y i, i < n x y → (remaining x y (i + 1)).card ≤ missedCap x y i) :
    momentWeightedCount (momentJointTable second checked).policy ≤
      ∑ x : Fin firstPacketSize, ∑ y : T,
        (paletteSize * price x y 0 +
          ∑ i ∈ range (n x y), (price x y (i + 1) - price x y i) * missedCap x y i) := by
  classical
  let table := momentJointTable second checked
  let firstCost (k : FirstKey) (tail : CoarseTail) :=
    routeCost second (k, tail) (table.first (k, tail))
  let cost (x : Fin firstPacketSize) (y : T) (p : Fin paletteSize) :=
    ∑ b : B, firstCost (p, x) (tailFibers (y, b))
  have cost_le (x : Fin firstPacketSize) (y : T) (p : Fin paletteSize)
      (route : FirstRoute (p, x)) :
      cost x y p ≤ ∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route :=
    sum_le_sum fun b _ => (exists_min_routeCost second ((p, x), tailFibers (y, b))).choose_spec route
  have reordered : momentWeightedCount table.policy =
      ∑ x : Fin firstPacketSize, ∑ y : T, ∑ p : Fin paletteSize, cost x y p :=
    table.momentWeightedCount_eq_tailFibers tailFibers
  rw [show momentWeightedCount (momentJointTable second checked).policy =
    momentWeightedCount table.policy from rfl, reordered]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  have bound := sum_cost_le_screened_offers (fun _ => 1) (cost x y) (remaining x y)
    (price x y) (n x y) (initial x y) (nested x y) (increasing x y)
    (fun i hi p hp hn => by
      obtain ⟨route, hr⟩ := accepted x y i hi p hp hn
      exact (cost_le x y p route).trans hr)
    (fun p hp => by
      obtain ⟨route, hr⟩ := fallback x y p hp
      exact (cost_le x y p route).trans hr)
  simp only [Nat.one_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin,
    Nat.mul_one, Nat.mul_comm (price x y 0)] at bound
  refine bound.trans (Nat.add_le_add_left (sum_le_sum fun i hi => ?_) _)
  exact Nat.mul_le_mul_left _ (cap_sound x y i (mem_range.mp hi))


set_option maxRecDepth 8192 in
/-- Certify a weighted cost using two fixed offers on each cell of a tail
partition. A cell is priced by two aggregate sums and palette counts. -/
theorem momentJointTable_count_le_offer_partitions {T B I : Type*}
    [Fintype T] [Fintype B] [DecidableEq T]
    (tailFibers : T × B ≃ CoarseTail)
    (second : Fin paletteSize → List Nat)
    (checked : ∀ j, secondPacketCheck j.val (second j) = true)
    (indices : Fin firstPacketSize → Finset I) (cells : Fin firstPacketSize → I → Finset T)
    (badFirst badSecond : Fin firstPacketSize → I → Finset (Fin paletteSize))
    (first next : Fin firstPacketSize → I → T → Nat) (penalty : Nat)
    (covers : ∀ x, (indices x).biUnion (cells x) = univ)
    (disjoint : ∀ x, (↑(indices x) : Set I).PairwiseDisjoint (cells x))
    (first_valid : ∀ x i, i ∈ indices x → ∀ y ∈ cells x i, ∀ p ∉ badFirst x i,
      ∃ route : FirstRoute (p, x),
        (∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route) ≤ first x i y)
    (next_valid : ∀ x i, i ∈ indices x → ∀ y ∈ cells x i, ∀ p ∉ badSecond x i,
      ∃ route : FirstRoute (p, x),
        (∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route) ≤ next x i y)
    (fallback_valid : ∀ x i, i ∈ indices x → ∀ y ∈ cells x i, ∀ p ∈ badFirst x i ∩ badSecond x i,
      ∃ route : FirstRoute (p, x),
        (∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route) ≤ first x i y + penalty) :
    momentWeightedCount (momentJointTable second checked).policy ≤
      ∑ x : Fin firstPacketSize, ∑ i ∈ indices x,
        ((paletteSize - (badFirst x i \ badSecond x i).card) * (∑ y ∈ cells x i, first x i y) +
          (badFirst x i \ badSecond x i).card * (∑ y ∈ cells x i, next x i y) +
          (badFirst x i ∩ badSecond x i).card * ((cells x i).card * penalty)) := by
  classical
  let table := momentJointTable second checked
  let cost (x : Fin firstPacketSize) (y : T) (p : Fin paletteSize) :=
    ∑ b : B, routeCost second ((p, x), tailFibers (y, b)) (table.first ((p, x), tailFibers (y, b)))
  have cost_le (x : Fin firstPacketSize) (y : T) (p : Fin paletteSize)
      (route : FirstRoute (p, x)) :
      cost x y p ≤ ∑ b : B, routeCost second ((p, x), tailFibers (y, b)) route :=
    sum_le_sum fun b _ => (exists_min_routeCost second ((p, x), tailFibers (y, b))).choose_spec route
  have sumCosts : momentWeightedCount table.policy =
      ∑ x : Fin firstPacketSize, ∑ y : T, ∑ p : Fin paletteSize, cost x y p :=
    table.momentWeightedCount_eq_tailFibers tailFibers
  rw [show momentWeightedCount (momentJointTable second checked).policy =
    momentWeightedCount table.policy from rfl, sumCosts]
  apply sum_le_sum
  intro x _
  simpa only [Fintype.card_fin] using sum_cost_le_two_offer_partition (cost x) univ
    (indices x) (cells x) (badFirst x) (badSecond x) (first x) (next x) penalty
    (covers x) (disjoint x)
    (fun i hi y hy p good => by
      obtain ⟨r, hr⟩ := first_valid x i hi y hy p good
      exact (cost_le x y p r).trans hr)
    (fun i hi y hy p good => by
      obtain ⟨r, hr⟩ := next_valid x i hi y hy p good
      exact (cost_le x y p r).trans hr)
    (fun i hi y hy p bad => by
      obtain ⟨r, hr⟩ := fallback_valid x i hi y hy p bad
      exact (cost_le x y p r).trans hr)

/-- Upper-bound the least-cost policy using binned costs on any nonempty
collection of replayable proposals. The per-key offset can include the
cost of decisions shared by all its proposals. -/
theorem momentJointTable_count_le_moments {I : Type*} [Fintype I] [DecidableEq I]
    (second : Fin paletteSize → List Nat)
    (checked : ∀ j, secondPacketCheck j.val (second j) = true)
    (eligible : JointKey → Finset I) (nonempty : ∀ k, (eligible k).Nonempty)
    (bin : JointKey → I → Nat) (cap : Nat) (hcap : ∀ k i, i ∈ eligible k → bin k i ≤ cap)
    (offset : JointKey → ℤ) (step : Nat)
    (replay : ∀ k i, i ∈ eligible k → ∃ r : FirstRoute k.1,
      (routeCost second k r : ℤ) ≤ offset k + (step : ℤ) * (bin k i : ℤ))
    (terms : Nat → Finset Nat) (coefficient : Nat → Nat → Nat → ℤ)
    (denominator : ℤ) (hdenominator : 0 ≤ denominator)
    (majorant : ∀ b < cap, ∀ m ≤ Fintype.card I, ∀ n ≤ m,
      (if n = m then denominator else 0) ≤ ∑ j ∈ terms m, coefficient b m j * (n.choose j : ℤ)) :
    let moment (b m j : Nat) : ℤ := ∑ k ∈ univ with (eligible k).card = m,
      (((eligible k).filter fun i => b < bin k i).card.choose j : ℤ)
    denominator * (momentWeightedCount (momentJointTable second checked).policy : ℤ) ≤
      denominator * (∑ k : JointKey, offset k) + (step : ℤ) *
        ∑ b ∈ range cap, ∑ m ∈ range (Fintype.card I + 1),
          ∑ j ∈ terms m, coefficient b m j * moment b m j := by
  classical
  dsimp only
  let hminimum (k : JointKey) := exists_min_image (eligible k) (bin k) (nonempty k)
  let pick (k : JointKey) := (hminimum k).choose
  have in_eligible (k : JointKey) : pick k ∈ eligible k := (hminimum k).choose_spec.1
  have replay_pick (k : JointKey) := replay k (pick k) (in_eligible k)
  let candidate (k : JointKey) : FirstRoute k.1 := (replay_pick k).choose
  have hchosen : (momentWeightedCount (momentJointTable second checked).policy : ℤ) ≤
      ∑ k : JointKey, (routeCost second k (candidate k) : ℤ) := by
    exact_mod_cast momentJointTable_cost_le second checked candidate
  have hsum := sum_le_sum (s := (univ : Finset JointKey)) fun k _ => (replay_pick k).choose_spec
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hmoment := cheapest_cost_le_stratified_moments (fun _ => 1) bin eligible pick cap
    (fun k => hcap k _ (in_eligible k)) in_eligible
    (fun k => (hminimum k).choose_spec.2) terms coefficient denominator majorant
  simp only [Nat.cast_one, one_mul] at hmoment
  calc
    _ ≤ denominator * ((∑ k : JointKey, offset k) + (step : ℤ) * (∑ k : JointKey, (bin k (pick k) : ℤ))) :=
      mul_le_mul_of_nonneg_left (hchosen.trans hsum) hdenominator
    _ = denominator * (∑ k : JointKey, offset k) + (step : ℤ) *
        (denominator * (∑ k : JointKey, (bin k (pick k) : ℤ))) := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hmoment (Int.natCast_nonneg _)) _

end Rubik.Cube.Slotnet61.Lookahead
