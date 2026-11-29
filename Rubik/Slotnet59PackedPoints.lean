module

public import Rubik.Slotnet59Prefix
import Mathlib.Tactic

/-! Sparse checkpoints check individual positions in their raw 48-bit encoding. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open TwoOptionNetwork

/-- A leaf packs the two 24-bit masks of each position into a 48-bit lane. -/
inductive PointTree where
  | bucket (count payload : Nat)
  | fork (cut : Nat) (left right : PointTree)

def pointAt (payload index : Nat) : BitVec 48 :=
  BitVec.ofNat 48 (payload >>> (48 * index))

/-- The search supplies a candidate index. Membership checks the bound and
reads the key back, so soundness does not require sorted input. -/
def pointLowerBound (payload : Nat) (key : BitVec 48) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if (pointAt payload mid).toNat < key.toNat then
          pointLowerBound payload key fuel (mid + 1) hi
        else
          pointLowerBound payload key fuel lo mid
      else lo

def PointTree.contains (tree : PointTree) (key : BitVec 48) : Bool :=
  match tree with
  | .bucket count payload =>
      let index := pointLowerBound payload key (count.log2 + 1) 0 count
      decide (index < count) && (pointAt payload index == key)
  | .fork cut left right =>
      if key.toNat < cut then left.contains key else right.contains key

def PointTree.all (test : BitVec 48 → Bool) : PointTree → Bool
  | .bucket count payload => (List.range count).all fun i => test (pointAt payload i)
  | .fork _ left right => left.all test && right.all test

theorem PointTree.contains_all (tree : PointTree) (test : BitVec 48 → Bool)
    (checked : tree.all test = true) (key : BitVec 48)
    (found : tree.contains key = true) : test key = true := by
  induction tree with
  | bucket count payload =>
    simp only [contains, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at found
    rw [← found.2]
    exact List.all_eq_true.mp checked _ (List.mem_range.mpr found.1)
  | fork cut left right ihLeft ihRight =>
    simp only [all, Bool.and_eq_true] at checked
    unfold contains at found
    split at found
    · exact ihLeft checked.1 found
    · exact ihRight checked.2 found

def advancePacked (stage : OneTurnStage) (choice : Bool) (key : BitVec 48) : BitVec 48 :=
  packGroups (ternaryOption stage choice (unpackGroups key))

def PointTree.check (tree : PointTree) (after : BitVec 48 → Bool) (stage : OneTurnStage) : Bool :=
  tree.all fun key => after (advancePacked stage false key) || after (advancePacked stage true key)

def PointSound (contains : BitVec 48 → Bool) (stages : List OneTurnStage) : Prop :=
  ∀ x, contains (packGroups x) = true → Routes (stages.map ternaryOption) x groupTarget

theorem targetPoints_sound : PointSound (fun key => key == packGroups groupTarget) [] := by
  intro x marked
  change x = groupTarget
  simpa only [unpack_packGroups] using congrArg unpackGroups (beq_iff_eq.mp marked)

theorem PointTree.check_fork (after : BitVec 48 → Bool) (stage : OneTurnStage)
    (cut : Nat) (left right : PointTree)
    (hl : left.check after stage = true) (hr : right.check after stage = true) :
    (fork cut left right).check after stage = true := by
  change (left.check after stage && right.check after stage) = true
  simp only [hl, hr, Bool.true_and]

theorem PointTree.sound (after : BitVec 48 → Bool) (stage : OneTurnStage)
    (rest : List OneTurnStage) (tree : PointTree) (previous : PointSound after rest)
    (checked : tree.check after stage = true) : PointSound tree.contains (stage :: rest) := by
  intro x marked
  have h := tree.contains_all _ checked _ marked
  simp only [advancePacked, unpack_packGroups, Bool.or_eq_true] at h
  exact h.elim (fun h => ⟨false, previous _ h⟩) (fun h => ⟨true, previous _ h⟩)

end Rubik.Cube.Slotnet59
