module

public import Rubik.Slotnet61LookaheadJointBudget
import Mathlib.Tactic

/-! It suffices to cover the joint keys with admissible route selections.
A certificate can overcount overlaps, so the score used to find the selections
does not enter the proof. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset

/-- At each key, select one of the marked routes. The marked routes may overlap. -/
structure JointCover (RouteIndex : Type) where
  marked : RouteIndex → JointKey → Bool
  pick : JointKey → RouteIndex
  pick_marked : ∀ k, marked (pick k) k = true
  route : (k : JointKey) → RouteIndex → FirstRoute k.1
  second : Fin paletteSize → List Nat
  second_ok : ∀ j, secondPacketCheck j.val (second j) = true

def JointCover.table {R : Type} (c : JointCover R) : JointTable :=
  ⟨fun k => c.route k (c.pick k), c.second, fun j => SecondPacketValid.ofCheck (c.second_ok j)⟩

noncomputable def JointCover.nextMask {R : Type} (c : JointCover R) (r : R) (k : JointKey) :
    CoarseTail :=
  tailOrdinal ((c.route k r).remaining (tailReference k.2))

private theorem sum_le_by_cover {K R : Type} [Fintype K] [Fintype R]
    (pick : K → R) (marked : R → K → Bool) (h : ∀ k, marked (pick k) k = true)
    (cost : R → K → Nat) :
    (∑ k, cost (pick k) k) ≤ ∑ r, ∑ k, if marked r k then cost r k else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  calc
    cost (pick k) k = if marked (pick k) k then cost (pick k) k else 0 := by simp [h]
    _ ≤ ∑ r, if marked r k then cost r k else 0 :=
      single_le_sum (f := fun r => if marked r k then cost r k else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ (pick k))

theorem JointCover.count_first_le {R : Type} [Fintype R] (c : JointCover R)
    (stage : Nat) (complement : Bool) :
    (univ.filter fun k => c.table.firstEvent stage complement k).card ≤
      ∑ r, (univ.filter fun k => c.marked r k &&
        ((c.route k r).firstWord[stage]?.getD false ^^ complement)).card := by
  rw [card_filter]
  simp only [card_filter, Bool.and_eq_true, ite_and]
  exact sum_le_by_cover c.pick c.marked c.pick_marked fun r k =>
    if (c.route k r).firstWord[stage]?.getD false ^^ complement then 1 else 0

theorem JointCover.count_tail_le {R : Type} [Fintype R] (c : JointCover R)
    (stage : Nat) (complement : Bool) :
    (∑ x : CoarseTail, c.table.outputMass x * c.table.tailCount stage complement x) ≤
      ∑ r, ∑ k, if c.marked r k then
        c.table.tailCount stage complement (c.nextMask r k) else 0 := by
  unfold JointTable.outputMass
  rw [← sum_by_output c.table.nextMask (c.table.tailCount stage complement)]
  exact sum_le_by_cover c.pick c.marked c.pick_marked fun r k =>
    c.table.tailCount stage complement (c.nextMask r k)

theorem JointCover.certifiedRates {R : Type} [Fintype R] (c : JointCover R)
    (first : ∀ i : Fin 61, i.val < 31 → (jointParameters i).limit < (jointParameters i).width →
      (∑ r, (univ.filter fun k => c.marked r k &&
        ((c.route k r).firstWord[i.val]?.getD false ^^ (jointParameters i).complement)).card) ≤
          (jointParameters i).numerator)
    (tail : ∀ i : Fin 61, 31 ≤ i.val → (jointParameters i).limit < (jointParameters i).width →
      (∑ r, ∑ k, if c.marked r k then
        c.table.tailCount (i.val - 31) (jointParameters i).complement (c.nextMask r k)
        else 0) ≤ (jointParameters i).numerator) :
    @CertifiedRates jointBudget _ c.table.policy :=
  c.table.certifiedRates
    (fun i hi hs => (c.count_first_le i.val (jointParameters i).complement).trans (first i hi hs))
    (fun i hi hs => (c.count_tail_le (i.val - 31) (jointParameters i).complement).trans (tail i hi hs))

end Rubik.Cube.Slotnet61.Lookahead
