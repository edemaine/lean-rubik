module

public import Rubik.Slotnet61LookaheadJointCover
public import Rubik.PackedFieldPerm
import Mathlib.Tactic

/-! Packed coarse-mask counts for the joint policy. The coarse mask is the
index of a 32-bit field. The high bit is available for comparisons. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open PackedDigits Network

structure PackedOption where
  tailSwaps : List (Fin 16 × Fin 16)
  prefixCost : Nat
  splitWord : Nat

structure PaletteGroup where
  costly : Nat
  size : Nat
  finishTotals : List (List Nat)

structure CostFields where
  base : Nat
  penalized : Nat
  guarded : Nat
  both : Nat

def costFields (scores stride penalty guard : Nat) (route : PackedOption) : CostFields :=
  let cost := preimageFields 5 route.tailSwaps scores + stride * route.prefixCost
  let extra := cost + penalty
  ⟨cost, extra, cost + guard, extra + guard⟩

/-- The three comparisons arise from the possible difference of the two
first-finisher penalties. The earlier route wins ties. -/
def comparisons (guard : Nat) (left right : CostFields) : Nat × Nat × Nat :=
  ((right.guarded - left.base) &&& guard,
   (right.guarded - left.penalized) &&& guard,
   (right.both - left.base) &&& guard)

def reverseComparisons (guard : Nat) (votes : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (guard ^^^ votes.1, guard ^^^ votes.2.2, guard ^^^ votes.2.1)

/-- Compute each pair once. The comparison for the later route is the
complement with the two unequal-penalty cases exchanged. -/
def comparisonRows (guard : Nat) : List CostFields → List (List (Nat × Nat × Nat))
  | [] => []
  | cost :: costs =>
    let row := costs.map (comparisons guard cost)
    ((guard, guard, guard) :: row) ::
      row.zipWith (fun vote row => reverseComparisons guard vote :: row)
        (comparisonRows guard costs)

def chooseVote (index costly : Nat) (row : (Nat × Nat × Nat) × Nat) : Nat :=
  let ((both, more, less), j) := row
  let left := costly.testBit index
  let right := costly.testBit j
  if left = right then both else if left then more else less

def winnerFields (index valid : Nat) (comparisons : List (Nat × Nat × Nat))
    (costly : Nat) : Nat :=
  (comparisons.zipIdx.map (chooseVote index costly)).foldl Nat.land valid

private theorem foldl_land_bit (masks : List Nat) (data i : Nat) :
    (masks.foldl Nat.land data).testBit i =
      (data.testBit i && masks.all (fun m => m.testBit i)) := by
  induction masks generalizing data with
  | nil => simp
  | cons mask masks ih =>
    simp only [List.foldl_cons, ih, List.all_cons]
    change ((data &&& mask).testBit i && _) = _
    rw [Nat.testBit_and, Bool.and_assoc]

theorem winnerFields_testBit (index valid : Nat) (comparisons : List (Nat × Nat × Nat))
    (costly lane : Nat) :
    (winnerFields index valid comparisons costly).testBit lane =
      (valid.testBit lane &&
        comparisons.zipIdx.all (fun row => (chooseVote index costly row).testBit lane)) := by
  rw [winnerFields, foldl_land_bit]
  simp [List.all_map, Function.comp_def]

/-- The guard bits become ones in base 2^32. Their sum fits in one digit. -/
def guardCount (hits : Nat) : Nat :=
  (hits >>> 31) % (2 ^ 32 - 1)

theorem guardCount_encode (xs : List Bool) (h : xs.length < 2 ^ 32 - 1) :
    guardCount (encode 32 (xs.map fun b => 2 ^ 31 * b.toNat)) = xs.countP id := by
  have hs : (xs.map Bool.toNat).sum = xs.countP id := by
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> simp [ih, Bool.toNat, Nat.add_comm]
  have hb : xs.countP id < 2 ^ 32 - 1 := (List.countP_le_length).trans_lt h
  unfold guardCount
  rw [show (xs.map fun b => 2 ^ 31 * b.toNat) = (xs.map Bool.toNat).map (2 ^ 31 * ·) by
    simp [List.map_map, Function.comp_def]]
  rw [encode_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide),
    encode_residue, hs, Nat.mod_eq_of_lt hb]

/-- Mask off the unused field bits before counting the selected lanes. -/
theorem guardCount_masked (lanes data : Nat) (h : lanes < 2 ^ 32 - 1) :
    guardCount (data &&& spreadRows 32 lanes (2 ^ 31)) =
      (List.ofFn fun j : Fin lanes => data.testBit (32 * j.val + 31)).countP id := by
  let votes := List.ofFn fun j : Fin lanes => data.testBit (32 * j.val + 31)
  let fields := votes.map fun b => 2 ^ 31 * b.toNat
  have hv : votes.length < 2 ^ 32 - 1 := by simpa [votes] using h
  have hf (x : Nat) (hx : x ∈ fields) : x < 2 ^ 32 := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> decide
  suffices data &&& spreadRows 32 lanes (2 ^ 31) = encode 32 fields by
    rw [this]
    exact guardCount_encode votes hv
  rw [encode_eq_packRows _ _ hf, spreadRows_eq (by decide : 0 < 32)]
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i / 32
  let b := i % 32
  have hb : b < 32 := Nat.mod_lt _ (by decide)
  have hi : i = 32 * j + b := (Nat.mod_add_div _ _).symm.trans (Nat.add_comm _ _)
  rw [hi, Nat.testBit_and, packRows_testBit _ _ _ _ hb, packRows_testBit _ _ _ _ hb]
  by_cases hj : j < lanes
  · simp only [fields, votes, List.getElem?_map, List.getElem?_ofFn,
      List.getElem?_replicate, hj, dite_true, ite_true, Option.map_some, Option.getD_some,
      Nat.testBit_two_pow]
    by_cases he : b = 31
    · simp only [he, decide_true, Bool.and_true]
      cases data.testBit (32 * j + 31) <;> decide
    · simp only [show 31 ≠ b from Ne.symm he, decide_false, Bool.and_false]
      cases data.testBit (32 * j + 31)
      · simp [Bool.toNat]
      · change false = ((2 : Nat) ^ 31).testBit b
        rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm he)]
  · simp only [fields, votes, List.getElem?_map, List.getElem?_ofFn, List.getElem?_replicate,
      hj, dite_false, ite_false, Option.map_none, Option.getD_none, Nat.zero_testBit, Bool.and_false]

structure RootSummary where
  first : List Nat
  tail : Nat

def RootSummary.zero : RootSummary := ⟨List.replicate 31 0, 0⟩

def RootSummary.add (a b : RootSummary) : RootSummary :=
  ⟨a.first.zipWith Nat.add b.first, a.tail + b.tail⟩

def PaletteGroup.branchCounts (group : PaletteGroup) (route : PackedOption)
    (index : Nat) : List Nat :=
  ((List.range 24).map fun j => if route.splitWord.testBit j then group.size else 0) ++
    (group.finishTotals[index]?.getD (List.replicate 7 0))

/-- Count the first-stage choices and the coarse output histogram. The tip
totals are counts within a single group of first palettes. -/
def packedRootSummary (scores penalty valid : Nat) (routes : List PackedOption)
    (groups : List PaletteGroup) : RootSummary :=
  let stride := spreadRows 32 65536 1
  let guard := stride <<< 31
  let costs := routes.map (costFields scores stride (stride * penalty) guard)
  let matrix := comparisonRows guard costs
  (routes.zip matrix).zipIdx |>.foldl (fun total ((route, votes), i) =>
    let row := groups.foldl (fun row group =>
      let hits := winnerFields i valid votes group.costly
      let count := guardCount hits
      row.add ⟨(group.branchCounts route i).map (count * ·),
        group.size * (hits >>> 31)⟩) RootSummary.zero
    total.add ⟨row.first, preimageFields 5 route.tailSwaps.reverse row.tail⟩) RootSummary.zero

end Rubik.Cube.Slotnet61.Lookahead
