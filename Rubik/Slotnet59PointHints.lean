module

public import Rubik.Slotnet59PackedPoints

/-! A point certificate can supply the option and successor bucket index for
each input. The kernel checks the successor key at that index. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open TwoOptionNetwork

/-- Follow the normal key comparisons, then check a supplied bucket index. -/
def PointTree.containsAt (tree : PointTree) (key : BitVec 48) (index : Nat) : Bool :=
  match tree with
  | .bucket count payload => decide (index < count) && (pointAt payload index == key)
  | .fork cut left right =>
    if key.toNat < cut then left.containsAt key index else right.containsAt key index

/-- Every key stored in a leaf, including any key unreachable by search, has
a route through the remaining stages. -/
def PointTree.Routed (stages : List OneTurnStage) : PointTree → Prop
  | .bucket count payload =>
      ∀ index < count, Routes (stages.map ternaryOption) (unpackGroups (pointAt payload index)) groupTarget
  | .fork _ left right => left.Routed stages ∧ right.Routed stages

theorem PointTree.routed_contains (tree : PointTree) (stages : List OneTurnStage)
    (routed : tree.Routed stages) : PointSound tree.contains stages := by
  intro x found
  induction tree with
  | bucket count payload =>
    simp only [contains, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at found
    simpa only [found.2, unpack_packGroups] using routed _ found.1
  | fork cut left right ihLeft ihRight =>
    unfold contains at found
    split at found
    · exact ihLeft routed.1 found
    · exact ihRight routed.2 found

theorem PointTree.routed_containsAt (tree : PointTree) (stages : List OneTurnStage)
    (routed : tree.Routed stages) (x : BitVec 24 × BitVec 24) (index : Nat)
    (found : tree.containsAt (packGroups x) index = true) :
    Routes (stages.map ternaryOption) x groupTarget := by
  induction tree with
  | bucket count payload =>
    simp only [containsAt, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at found
    simpa only [found.2, unpack_packGroups] using routed _ found.1
  | fork cut left right ihLeft ihRight =>
    unfold containsAt at found
    split at found
    · exact ihLeft routed.1 found
    · exact ihRight routed.2 found

theorem PointTree.routed_of_check (after : BitVec 48 → Bool) (stage : OneTurnStage)
    (rest : List OneTurnStage) (tree : PointTree) (previous : PointSound after rest)
    (checked : tree.check after stage = true) : tree.Routed (stage :: rest) := by
  induction tree with
  | bucket count payload =>
    intro index bound
    have h := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
    simp only [Bool.or_eq_true] at h
    exact h.elim (fun h => ⟨false, previous _ h⟩) (fun h => ⟨true, previous _ h⟩)
  | fork cut left right ihLeft ihRight =>
    simp only [check, all, Bool.and_eq_true] at checked
    exact ⟨ihLeft checked.1, ihRight checked.2⟩

/-- The low bit encodes the option, and the other seven bits give the index
in its successor bucket. -/
def routeHint (after : PointTree) (stage : OneTurnStage) (key : BitVec 48)
    (hint : Nat) : Bool :=
  after.containsAt (advancePacked stage (hint.testBit 0) key) (hint / 2)

def checkPointBucket (after : PointTree) (stage : OneTurnStage) (count keys hints : Nat) : Bool :=
  (List.range count).all fun index =>
    routeHint after stage (pointAt keys index) ((hints >>> (8 * index)) % 256)

theorem pointBucket_routed (after : PointTree) (stage : OneTurnStage) (rest : List OneTurnStage)
    (count keys hints : Nat) (previous : after.Routed rest)
    (checked : checkPointBucket after stage count keys hints = true) :
    (PointTree.bucket count keys).Routed (stage :: rest) := by
  intro index bound
  have h := List.all_eq_true.mp checked _ (List.mem_range.mpr bound)
  refine ⟨_, after.routed_containsAt rest previous _ _ h⟩

theorem PointTree.routed_fork (stages : List OneTurnStage)
    (cut : Nat) (left right : PointTree) (hl : left.Routed stages) (hr : right.Routed stages) :
    (fork cut left right).Routed stages := ⟨hl, hr⟩

end Rubik.Cube.Slotnet59
