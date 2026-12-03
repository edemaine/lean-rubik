module

public import Rubik.Slotnet61LookaheadFirstGoodPrefix
import all Rubik.Slotnet61LookaheadFirstGoodPrefix

/-! Count cuts that have multiple routing words with a forced third decision. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork PackedDigits

private def thirdStage : SwapOptions 24 := split24[2]'(by decide)

/-- The two-route threshold holds in one branch and the other branch is
unreachable. Every routing word therefore starts with the same bit. -/
def ForcedThird (b : Bool) (x : BitVec 24) : Prop :=
  2 ≤ routeMultiplicityCount 255#24 (split24.drop 3) (eval bitSwap (thirdStage b) x) ∧
    routeMultiplicityCount 255#24 (split24.drop 3) (eval bitSwap (thirdStage (!b)) x) = 0

theorem ForcedThird.route_bit {b : Bool} {x : BitVec 24} (h : ForcedThird b x)
    (r : Route (split24.drop 2) x 255#24) : r.word.head? = some b := by
  have he : split24.drop 2 = thirdStage :: split24.drop 3 := by rfl
  let route : Route (thirdStage :: split24.drop 3) x 255#24 := he ▸ r
  have hw : route.word = r.word := by
    unfold route
    cases he
    rfl
  rw [← hw]
  cases hr : route.word with
  | nil =>
    have hl := route.length_eq
    simp [hr] at hl
  | cons selected rest =>
    have hl := route.length_eq
    have ht := route.routes
    rw [hr, eval_chosenSwaps_cons] at ht
    simp only [hr, List.length_cons, Nat.succ.injEq] at hl
    by_cases hn : selected = b
    · simp [hn]
    · have hs : selected = !b := by cases selected <;> cases b <;> simp_all
      let suffix : Route (split24.drop 3) (eval bitSwap (thirdStage selected) x) 255#24 :=
        ⟨rest, hl, ht⟩
      have hp := List.length_pos_of_mem suffix.mem_singletonRoutingWords
      rw [singletonRoutingWords_length, hs, h.2] at hp
      exact (Nat.lt_irrefl 0 hp).elim

private def forcedThirdBitmap (b : Bool) : Nat :=
  match routeMultiplicity 255#24 (split24.drop 3) with
  | (reached, repeated) =>
    forceNat repeated fun repeated =>
    forceNat reached fun reached =>
      dropBits (preimageSteps (thirdStage b) repeated) (preimageSteps (thirdStage (!b)) reached)

private theorem forcedThirdBitmap_testBit (b : Bool) (x : BitVec 24) :
    (forcedThirdBitmap b).testBit x.toNat = true ↔ ForcedThird b x := by
  have h := (routeMultiplicity_testBit 255#24 (eval bitSwap (thirdStage b) x) (split24.drop 3)).2
  have h' := (routeMultiplicity_testBit 255#24 (eval bitSwap (thirdStage (!b)) x) (split24.drop 3)).1
  unfold forcedThirdBitmap
  generalize he : routeMultiplicity 255#24 (split24.drop 3) = pair
  obtain ⟨reached, repeated⟩ := pair
  rw [he] at h h'
  simp only [forceNat_eq, dropBits_testBit, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    preimageSteps_eq, stagePreimageBitmap_testBit, h, h', ForcedThird]
  omega

def forcedCutTotal (b : Bool) : Nat := if b then 51695 else 51542
def forcedInputTotal (b : Bool) : Nat := if b then 52520 else 52421

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem forcedCuts_checked (b : Bool) :
    countPow 24 (forcedThirdBitmap b) = forcedCutTotal b := by
  cases b <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem forcedInputs_checked (b : Bool) :
    countPow 24 (singletonInput (forcedThirdBitmap b)) = forcedInputTotal b := by
  cases b <;> decide +kernel

theorem forcedThird_cut_count (b : Bool) :
    Nat.card {x : BitVec 24 // ForcedThird b x} = forcedCutTotal b := by
  let e := Equiv.subtypeEquiv
    (p := ForcedThird b)
    (q := fun i : Fin (2 ^ 24) => (forcedThirdBitmap b).testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv (fun x => (forcedThirdBitmap_testBit b x).symm)
  exact (Nat.card_congr e).trans ((card_setBits _ _).trans
    ((countPow_eq _ _).symm.trans (forcedCuts_checked b)))

theorem forcedThird_input_count (b : Bool) :
    Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧ ForcedThird b (firstGoodAfterPrefix x)} =
      forcedInputTotal b :=
  count_singleton_input _ _ _ (forcedThirdBitmap_testBit b) (forcedInputs_checked b)

end Rubik.Cube.Slotnet61.Lookahead
