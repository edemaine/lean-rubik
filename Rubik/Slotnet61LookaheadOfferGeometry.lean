module
public import Rubik.PackedOfferHistogram
public import Rubik.Slotnet61LookaheadEligibilityMass
public import Rubik.Slotnet61LookaheadFirstGoodPolicy
public import Rubik.Slotnet61LookaheadIndex
import all Rubik.Slotnet61LookaheadFirstGoodPolicy
import Mathlib.Tactic

/-! Check the splitter words that supply the wire maps and palette overlaps
for a two-offer histogram. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.OfferGeometry

open Rubik.Network Rubik.PackedDigits Rubik.PackedDigits.OfferHistogram
open Finset

/-- A suffix word and the induced wire maps on the two groups. The smaller
maps run backwards, from the target coordinates to the cut coordinates. -/
structure Geometry where
  word : Nat
  palette : List (Fin 8 × Fin 8)
  tail : List (Fin 16 × Fin 16)

def suffixWord (word : Nat) : List Bool :=
  (List.range (split24.drop 2).length).map fun stage => word.testBit (2 + stage)

/-- Canonical cut coordinates list the occupied wires in increasing order,
then list the unoccupied wires in increasing order. -/
def cutWires (cut : BitVec 24) (occupied : Bool) : List (Fin 24) :=
  (List.finRange 24).filter fun i => cut.getLsbD i.val == occupied

def check (cut : BitVec 24) (g : Geometry) : Bool :=
  let swaps := chosenSwaps (split24.drop 2) (suffixWord g.word)
  let undo := (wirePermutation swaps).symm
  let occupied := cutWires cut true
  let vacant := cutWires cut false
  let left := wirePermutation g.palette
  let right := wirePermutation g.tail
  occupied.length == 8 && vacant.length == 16 &&
    (List.finRange 8).all (fun i => occupied[(left i).val]? == some (undo (Fin.castAdd 16 i))) &&
    (List.finRange 16).all (fun i => vacant[(right i).val]? == some (undo (Fin.natAdd 8 i)))

theorem check_wires (cut : BitVec 24) (g : Geometry) (h : check cut g = true) :
    let undo := (wirePermutation (chosenSwaps (split24.drop 2) (suffixWord g.word))).symm
    (cutWires cut true).length = 8 ∧ (cutWires cut false).length = 16 ∧
      (∀ i : Fin 8, (cutWires cut true)[(wirePermutation g.palette i).val]? =
        some (undo (Fin.castAdd 16 i))) ∧
      ∀ i : Fin 16, (cutWires cut false)[(wirePermutation g.tail i).val]? =
        some (undo (Fin.natAdd 8 i)) := by
  simpa only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies,
    and_assoc] using h

/-- The palette masks on which this route needs its first finisher's
nonpreferred branch, in the cut coordinates. -/
def badSeeds : List Nat := [23, 86, 106, 232, 169, 149]

theorem badSeeds_eq : badSeeds = badPaletteMasks 0 := by
  unfold badPaletteMasks badPaletteRepresentatives
  decide +kernel

def Geometry.badList (g : Geometry) : List (BitVec 8) :=
  badSeeds.map fun m => Rubik.eval bitSwap g.palette (BitVec.ofNat 8 m)

theorem Geometry.badList_nodup (g : Geometry) : g.badList.Nodup := by
  unfold Geometry.badList
  change (badSeeds.map
    (⇑(Rubik.eval bitSwap g.palette) ∘ BitVec.ofNat 8)).Nodup
  rw [← List.map_map]
  apply List.Nodup.map _
  · decide +kernel
  · exact (Rubik.eval bitSwap g.palette).injective

theorem Geometry.mem_badList (g : Geometry) (x : BitVec 8) :
    x ∈ g.badList ↔
      ((Rubik.eval bitSwap g.palette).symm x).toNat ∈ badPaletteMasks 0 := by
  rw [← badSeeds_eq]
  simp only [Geometry.badList, List.mem_map, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨m, hm, hx⟩
    have bound : m < 256 := by
      have checked : badSeeds.all (fun m => m < 256) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp checked m hm)
    have eq := congrArg BitVec.toNat hx
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at eq
    simpa only [← eq] using hm
  · intro hx
    exact ⟨_, hx, by simp⟩

def overlap (a b : Geometry) : Nat :=
  (a.badList.filter fun p => b.badList.contains p).length

theorem overlap_eq (a b : Geometry) :
    overlap a b = (a.badList.toFinset ∩ b.badList.toFinset).card := by
  classical
  unfold overlap
  rw [← List.toFinset_card_of_nodup
    (a.badList_nodup.filter fun p => b.badList.contains p)]
  congr 1
  ext p
  simp

/-- Intersect first- and second-offer partitions to form the cells. Omitting
empty intersections keeps the executable replay sparse. -/
def cellsFromOffers (first second : List (Geometry × Nat)) : List Cell :=
  first.zipIdx.flatMap fun ((a, firstMask), i) =>
    second.zipIdx.filterMap fun ((b, secondMask), j) =>
      forceNat (firstMask &&& secondMask) fun mask =>
        if mask = 0 then none else some ⟨i, j, overlap a b, mask⟩

def cutFromOffers (mass : Nat) (routes : List Geometry) (first second : List Nat) : Cut 16 :=
  ⟨mass, routes.map Geometry.tail, cellsFromOffers (routes.zip first) (routes.zip second)⟩

/-- Check the word-induced palette counts and wire maps for a packed cut. -/
def checkCut (mask : BitVec 24) (mass : Nat) (routes : List Geometry) (cut : Cut 16) : Bool :=
  cut.mass == mass &&
    cut.routes == routes.map Geometry.tail &&
    routes.all (check mask) &&
    cut.cells.all fun cell =>
      match routes[cell.first]?, routes[cell.second]? with
      | some a, some b => cell.missed == overlap a b
      | _, _ => false

theorem checkCut_metadata (mask : BitVec 24) (mass : Nat) (routes : List Geometry)
    (cut : Cut 16) (h : checkCut mask mass routes cut = true) :
    cut.mass = mass ∧ cut.routes = routes.map Geometry.tail ∧
      ∀ g ∈ routes, check mask g = true := by
  simp only [checkCut, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem checkCut_overlap (mask : BitVec 24) (mass : Nat) (routes : List Geometry) (cut : Cut 16)
    (h : checkCut mask mass routes cut = true) (cell : Cell) (hc : cell ∈ cut.cells) :
    ∃ a b, routes[cell.first]? = some a ∧ routes[cell.second]? = some b ∧
      cell.missed = (a.badList.toFinset ∩ b.badList.toFinset).card := by
  simp only [checkCut, Bool.and_eq_true, List.all_eq_true] at h
  have condition := h.2 cell hc
  cases ha : routes[cell.first]? <;> cases hb : routes[cell.second]? <;>
    simp_all [overlap_eq]

theorem eval_getLsbD {n : Nat} (swaps : List (Fin n × Fin n)) (x : BitVec n)
    (i : Fin n) :
    (Rubik.eval bitSwap swaps x).getLsbD i.val =
      x.getLsbD ((wirePermutation swaps).symm i).val := by
  induction swaps generalizing x with
  | nil => rfl
  | cons swap rest ih =>
    rw [Rubik.eval_cons, Equiv.Perm.mul_apply, ih]
    rw [show bitSwap swap x = swapBits swap.1 swap.2 x from rfl,
      getLsbD_swapBits]
    unfold wirePermutation
    rw [Rubik.eval_cons]
    rfl

def check_route (cut : BitVec 24) (g : Geometry) (h : check cut g = true) :
    Route (split24.drop 2) cut 255#24 := by
  refine ⟨suffixWord g.word, by simp [suffixWord], ?_⟩
  let swaps := chosenSwaps (split24.drop 2) (suffixWord g.word)
  change Rubik.eval bitSwap swaps cut = 255#24
  have wires := check_wires cut g h
  have member {b : Bool} {j : Fin 24} {k : Nat} (hj : (cutWires cut b)[k]? = some j) :
      cut.getLsbD j.val = b := by
    have mem := List.mem_of_getElem? hj
    simpa [cutWires] using mem
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (Rubik.eval bitSwap swaps cut).getLsbD (⟨i, hi⟩ : Fin 24).val = _
  rw [eval_getLsbD]
  by_cases left : i < 8
  · exact (member (wires.2.2.1 ⟨i, left⟩)).trans (by
      simpa only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and] using
        (show Nat.testBit 255 i = true from by
          have hw : ∀ j : Fin 8, Nat.testBit 255 j.val = true := by decide
          exact hw ⟨i, left⟩).symm)
  · have index : (⟨i, hi⟩ : Fin 24) = Fin.natAdd 8 (⟨i - 8, by omega⟩ : Fin 16) :=
      Fin.ext (by simp; omega)
    rw [index]
    exact (member (wires.2.2.2 ⟨i - 8, by omega⟩)).trans (by
      symm
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      apply Nat.testBit_eq_false_of_lt
      exact (show 255 < 2 ^ (8 : Nat) by decide).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Every eight-of-twenty-four input contributes to exactly one cut. -/
theorem total_cut_mass :
    ∑ x : Fin (2 ^ 24), planeCount x.val cutWeightPlanes = 735471 := by
  classical
  change (∑ x : Fin (2 ^ 24), planeCount (BitVec.ofFin x).toNat cutWeightPlanes) = _
  simp_rw [cutWeightPlanes_sound]
  rw [Finset.sum_comm]
  have point (i : Fin (2 ^ 24)) :
      (∑ x : Fin (2 ^ 24),
        if (BitVec.ofFin i).cpop.toNat = 8 ∧
          firstGoodAfterPrefix (BitVec.ofFin i) = BitVec.ofFin x then 1 else 0) =
      (if (BitVec.ofFin i).cpop.toNat = 8 then 1 else 0) := by
    by_cases hw : (BitVec.ofFin i).cpop.toNat = 8
    · rw [ite_eq_left hw, Finset.sum_eq_single (firstGoodAfterPrefix (BitVec.ofFin i)).toFin]
      · simp [hw]
      · intro j _ hj
        have off : firstGoodAfterPrefix (BitVec.ofFin i) ≠ BitVec.ofFin j := by
          intro eq
          exact hj (congrArg BitVec.toFin eq).symm
        simp [off]
      · simp
    · simp [hw]
  simp_rw [point, ← Finset.card_filter]
  let e : {x : Fin (2 ^ 24) // (BitVec.ofFin x).cpop.toNat = 8} ≃ WeightMask 24 8 :=
    { toFun := fun x => ⟨BitVec.ofFin x.val, x.property⟩
      invFun := fun x => ⟨x.val.toFin, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr
    (Equiv.subtypeEquivRight (fun x => by simp) |>.trans e),
    ← Fintype.card_congr (Rubik.PackedChoose.weightOrdinal 24 8), Fintype.card_fin]
  decide

/-- The total mass and distinct cut indices certify complete coverage of
the positive prefix fibers. -/
theorem cut_mass_covers (cuts : Finset (Fin (2 ^ 24)))
    (total : ∑ x ∈ cuts, planeCount x.val cutWeightPlanes = 735471)
    (x : Fin (2 ^ 24)) (positive : 0 < planeCount x.val cutWeightPlanes) : x ∈ cuts := by
  by_contra hx
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : Fin (2 ^ 24) =>
    planeCount y.val cutWeightPlanes) (Finset.subset_univ (insert x cuts)) (by intros; omega)
  rw [Finset.sum_insert hx, total, total_cut_mass] at h
  omega

/-- An original input whose fixed prefix leaves just one available suffix. -/
abbrev SingletonInput := {x : BitVec 24 // x.cpop.toNat = 8 ∧
  routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = 1}

noncomputable instance : Fintype SingletonInput := by
  letI : Finite SingletonInput := Finite.of_injective (fun x : SingletonInput => x.val.toFin)
    (fun _ _ h => Subtype.ext (BitVec.eq_of_toNat_eq (congrArg Fin.val h)))
  exact Fintype.ofFinite _

/-- A single available route receives all 70 palettes at each input tail.
Its wire permutation preserves the uniform histogram, independently of the
first finisher's failures. -/
theorem singleton_histogram {T : Type*} [Fintype T] [DecidableEq T]
    (transport : SingletonInput → Equiv.Perm T) (output : T) :
    (∑ x : SingletonInput, ∑ input : T,
      if transport x input = output then (70 : Nat) else 0) = 2076410 := by
  have count : Fintype.card SingletonInput = 29663 := by
    rw [← Nat.card_eq_fintype_card]
    exact firstGood_singleton_count
  have uniform (x : SingletonInput) :
      (∑ input : T, if transport x input = output then (70 : Nat) else 0) = 70 := by
    rw [Finset.sum_eq_single ((transport x).symm output)]
    · simp
    · intro j _ hj
      rw [ite_eq_right]
      intro eq
      exact (hj ((transport x).eq_symm_apply.mpr eq)).elim
    · simp
  simp [uniform, count]

end Rubik.Cube.Slotnet61.Lookahead.OfferGeometry
