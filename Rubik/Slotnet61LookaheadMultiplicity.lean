module

public import Rubik.Slotnet61LookaheadFirstGoodPrefix
public import Rubik.PackedPlaneCounts
import all Rubik.Slotnet61LookaheadFirstGoodPrefix
import Mathlib.Tactic

/-! Backward multiplicities computed on packed sets of masks. Each layer
adds the two pullbacks of the next layer, keeping both successful choices
when they lead to the same mask. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork PackedDigits

private def forcePlanes {A : Type} (data : List Nat) (k : List Nat → A) : A :=
  match data with
  | [] => k []
  | p :: ps => forceNat p fun p => forcePlanes ps fun ps => k (p :: ps)

private theorem forcePlanes_eq {A : Type} (data : List Nat) (k : List Nat → A) :
    forcePlanes data k = k data := by
  induction data generalizing k with
  | nil => rfl
  | cons p ps ih => simp only [forcePlanes, forceNat_eq, ih]

/-- Sum the lane values by aligning and adding the two halves at
each step. Only a single lane remains at the end. -/
def sumLanesPow : Nat → List Nat → Nat
  | 0, ps => planeCount 0 ps
  | n + 1, ps =>
    forcePlanes ps fun ps =>
      let half := 2 ^ n
      sumLanesPow n (addPlaneCounts 0 (ps.map (· % 2 ^ half)) (ps.map (· >>> half)))

theorem sumLanesPow_eq (n : Nat) (ps : List Nat) :
    sumLanesPow n ps = ∑ i ∈ Finset.range (2 ^ n), planeCount i ps := by
  induction n generalizing ps with
  | zero => simp [sumLanesPow]
  | succ n ih =>
    rw [sumLanesPow, forcePlanes_eq, ih, pow_succ, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have readLow : ∀ data : List Nat, planeCount i (data.map (· % 2 ^ (2 ^ n))) = planeCount i data := by
      intro data
      induction data with
      | nil => rfl
      | cons x xs hx =>
        simp only [List.map_cons, planeCount, Nat.testBit_mod_two_pow,
          decide_eq_true (Finset.mem_range.mp hi), Bool.true_and, hx]
    have readHigh : ∀ data : List Nat,
        planeCount i (data.map (· >>> (2 ^ n))) = planeCount (2 ^ n + i) data := by
      intro data
      induction data with
      | nil => rfl
      | cons x xs hx =>
        simp only [List.map_cons, planeCount, Nat.testBit_shiftRight, hx]
    simp only [planeCount_addPlaneCounts, Nat.zero_testBit, Bool.toNat_false, Nat.zero_add,
      readLow, readHigh]

private theorem sumLanesPow_bitmap (n data : Nat) :
    sumLanesPow n [data] = countSetBits (2 ^ n) data := by
  rw [sumLanesPow_eq, ← card_setBits]
  simp only [planeCount, mul_zero, add_zero, ← Fin.sum_univ_eq_sum_range]
  classical
  have h := Fintype.card_of_subtype (p := fun i : Fin (2 ^ n) => data.testBit i.val = true)
    ((Finset.univ : Finset (Fin (2 ^ n))).filter fun i => data.testBit i.val = true)
    (fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  rw [Nat.card_eq_fintype_card, h, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases data.testBit i.val <;> rfl

/-- Pull back and add the two count tables for one routing stage. -/
def routeCountStep {n : Nat} (t : SwapOptions n) (data : List Nat) : List Nat :=
  forcePlanes data fun counts =>
    addPlaneCounts 0 (counts.map (preimageSteps (t false))) (counts.map (preimageSteps (t true)))

/-- Count all successful continuations to the terminal mask. -/
def routeCountPlanes {n : Nat} (target : BitVec n) : List (SwapOptions n) → List Nat
  | [] => [1 <<< target.toNat]
  | t :: ts => routeCountStep t (routeCountPlanes target ts)

private theorem planeCount_preimageSteps {n : Nat} (s : List (Fin n × Fin n))
    (x : BitVec n) (data : List Nat) :
    planeCount x.toNat (data.map (preimageSteps s)) =
      planeCount (eval bitSwap s x).toNat data := by
  induction data with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, planeCount, preimageSteps_eq, stagePreimageBitmap_testBit, ih]

theorem routeCountPlanes_sound {n : Nat} (target x : BitVec n) (stages : List (SwapOptions n)) :
    planeCount x.toNat (routeCountPlanes target stages) =
      routeMultiplicityCount target stages x := by
  induction stages generalizing x with
  | nil =>
    simp only [routeCountPlanes, planeCount, routeMultiplicityCount, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.testBit_two_pow]
    by_cases h : x = target
    · subst x
      simp
    · have hn : target.toNat ≠ x.toNat := fun he => h (BitVec.eq_of_toNat_eq he.symm)
      simp [h, hn]
  | cons t ts ih =>
    simp only [routeCountPlanes, routeCountStep, forcePlanes_eq, planeCount_addPlaneCounts, Nat.zero_testBit,
      Bool.toNat_false, Nat.zero_add, planeCount_preimageSteps, ih, routeMultiplicityCount]

/-- Keep active lanes whose stored count is exactly the requested value. -/
def selectCount : List Nat → Nat → Nat → Nat
  | [], value, active => if value = 0 then active else 0
  | p :: ps, value, active => forceNat
      (if value.testBit 0 then active &&& p else dropBits active p) fun next =>
        selectCount ps (value >>> 1) next

theorem selectCount_testBit (ps : List Nat) (value active lane : Nat) :
    (selectCount ps value active).testBit lane = (active.testBit lane &&
      decide (planeCount lane ps = value)) := by
  induction ps generalizing active value with
  | nil =>
    by_cases h : value = 0 <;> simp [selectCount, planeCount, h, eq_comm]
  | cons p ps ih =>
    simp only [selectCount, forceNat_eq, ih, planeCount, Nat.shiftRight_one]
    have hv : value = (value.testBit 0).toNat + 2 * (value / 2) := by
      rw [Nat.testBit_zero]
      by_cases h : value % 2 = 1
      · simp [h]
        omega
      · simp [h]
        omega
    have he : (p.testBit lane).toNat + 2 * planeCount lane ps = value ↔
        p.testBit lane = value.testBit 0 ∧ planeCount lane ps = value / 2 := by
      cases hp : p.testBit lane <;> cases hb : value.testBit 0 <;>
        simp [hb] at hv ⊢ <;> omega
    simp only [he]
    cases hb : value.testBit 0 <;>
      simp [Nat.testBit_and, dropBits_testBit, Bool.and_assoc]

/-- A table with this many planes stores counts below the next power of two. -/
theorem planeCount_lt_pow_length (lane : Nat) (ps : List Nat) :
    planeCount lane ps < 2 ^ ps.length := by
  induction ps with
  | nil => simp [planeCount]
  | cons p ps ih =>
    simp only [planeCount, List.length_cons, pow_succ, Nat.mul_two]
    cases p.testBit lane <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- Any set of successful routes is bounded by the backward multiplicity. -/
theorem route_finset_card_le_multiplicity {n : Nat} {stages : List (SwapOptions n)}
    {input target : BitVec n} (routes : Finset (Route stages input target)) :
    routes.card ≤ routeMultiplicityCount target stages input := by
  classical
  have inj : Function.Injective (fun r : Route stages input target => r.word) := by
    intro a b h
    cases a
    cases b
    cases h
    rfl
  have sub : routes.image (fun r => r.word) ⊆ (singletonRoutingWords target stages input).toFinset := by
    intro w hw
    obtain ⟨route, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.mem_toFinset.mpr route.mem_singletonRoutingWords
  rw [← Finset.card_image_of_injective routes inj, ← singletonRoutingWords_length]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

/-- Distribution of the number of suffix words on original first masks.
The two preferred prefix decisions transport the packed count planes. -/
def firstGoodMultiplicityHistogram (limit : Nat) : List Nat :=
  forcePlanes (routeCountPlanes 255#24 (split24.drop 2)) fun counts =>
    forcePlanes (counts.map firstGoodPrefixPreimage) fun inputCounts =>
      forceNat (weightBitmap 24 8) fun active =>
        (List.range limit).map fun n => sumLanesPow 24 [selectCount inputCounts n active]

theorem firstGoodMultiplicityHistogram_sound {limit n : Nat} (hn : n < limit) :
    (firstGoodMultiplicityHistogram limit)[n]?.getD 0 =
      Nat.card {x : BitVec 24 // x.cpop.toNat = 8 ∧
        routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = n} := by
  simp only [firstGoodMultiplicityHistogram, forcePlanes_eq, forceNat_eq, List.getElem?_map,
    List.getElem?_range hn, Option.map_some, Option.getD_some]
  let data := selectCount ((routeCountPlanes 255#24 (split24.drop 2)).map firstGoodPrefixPreimage)
    n (weightBitmap 24 8)
  have hread (x : BitVec 24) (xs : List Nat) :
      planeCount x.toNat (xs.map firstGoodPrefixPreimage) =
        planeCount (firstGoodAfterPrefix x).toNat xs := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, planeCount, firstGoodPrefixPreimage_testBit, ih]
  let e := Equiv.subtypeEquiv
    (p := fun x : BitVec 24 => x.cpop.toNat = 8 ∧
      routeMultiplicityCount 255#24 (split24.drop 2) (firstGoodAfterPrefix x) = n)
    (q := fun i : Fin (2 ^ 24) => data.testBit i.val = true)
    (BitVec.equivFin (m := 24)).toEquiv fun x => by
      change _ ↔ data.testBit x.toNat = true
      simp only [data, selectCount_testBit, weightBitmap_testBit, hread, routeCountPlanes_sound,
        Bool.and_eq_true, decide_eq_true_eq]
  exact (sumLanesPow_bitmap _ _).trans ((card_setBits _ _).symm.trans (Nat.card_congr e).symm)

end Rubik.Cube.Slotnet61.Lookahead
