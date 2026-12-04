module
public import Rubik.PackedRouteHistogram
import Mathlib.Tactic

/-! Replay a histogram produced by choosing two offers on each cell of a
partition. The replay checks entire packed rows and returns one equality for
every lane of the histogram. -/

@[expose] public section

namespace Rubik.PackedDigits.OfferHistogram

open Finset Rubik.Network

variable {n : Nat}

/-- One cell in input coordinates. The two indices refer to the cut's routes. -/
structure Cell where
  first : Nat
  second : Nat
  missed : Nat
  mask : Nat

/-- A cut with its input multiplicity and the inverse wire maps of the offers. -/
structure Cut (n : Nat) where
  mass : Nat
  routes : List (List (Fin n × Fin n))
  cells : List Cell

/-- First offer successes, followed by second offer successes. In the event
that both offers fail, the fallback uses the first offer plus a penalty. -/
def Cell.weight (cell : Cell) (r : Nat) : Nat :=
  (if r = cell.first then 64 + cell.missed else 0) +
    (if r = cell.second then 6 - cell.missed else 0)

def Cell.valid (routes : Nat) (cell : Cell) : Bool :=
  cell.first < routes && cell.second < routes && cell.missed ≤ 6

theorem Cell.weight_le (cell : Cell) (r : Nat) (h : cell.missed ≤ 6) :
    cell.weight r ≤ 70 := by
  unfold Cell.weight
  split <;> split <;> omega

/-- Starting from weights 64 and 6, transfer one unit from the second offer
to the first for each palette that both miss. The transfer cancels when
both offers use the same route. -/
theorem Cell.weight_eq_transfer (cell : Cell) (r : Nat) (h : cell.missed ≤ 6) :
    cell.weight r +
      (if r = cell.second ∧ r ≠ cell.first then cell.missed else 0) =
      (if r = cell.first then 64 else 0) + (if r = cell.second then 6 else 0) +
        (if r = cell.first ∧ r ≠ cell.second then cell.missed else 0) := by
  unfold Cell.weight
  split_ifs <;> omega

/-- Pool the transfer across palettes. Each palette uses just the masks of
the first and second offers that miss it. -/
theorem pooled_transfer {R P : Type*} [DecidableEq R] [DecidableEq P]
    (bad : R → Finset P) (a b r : R) :
    (if r = a ∧ r ≠ b then (bad a ∩ bad b).card else 0) =
      ∑ p ∈ bad r, if r = a ∧ r ≠ b ∧ p ∈ bad b then 1 else 0 := by
  by_cases h : r = a ∧ r ≠ b
  · obtain ⟨rfl, h⟩ := h
    simp [h]
  · simp only [← and_assoc, h, false_and, ↓reduceIte, sum_const_zero]

/-- Perform pooled transfers on packed rows. The pointwise balance proves
that subtracting the debit from the whole integer gives the intended row. -/
theorem encodeFin_transfer (width : Nat) (initial credit debit result : Fin n → Nat)
    (balance : ∀ i, result i + debit i = initial i + credit i) :
    encodeFin width result =
      encodeFin width initial + encodeFin width credit - encodeFin width debit := by
  have packed := congrArg (encodeFin width) (funext balance)
  simp only [encodeFin_add] at packed
  omega

def addCell (index : Nat) (cell : Cell) (total : Nat) : Nat :=
  let w := cell.weight index
  if w = 0 then total else w * cell.mask + total

private theorem addCell_eq (r : Nat) (c : Cell) (total : Nat) :
    addCell r c total = c.weight r * c.mask + total := by
  by_cases h : c.weight r = 0 <;> simp [addCell, h]

/-- Pack the multiplicity-weighted inputs to a route. -/
def Cut.input (cut : Cut n) (index : Nat) : Nat :=
  cut.mass * cut.cells.foldr (addCell index) 0

private theorem Cut.input_eq (cut : Cut n) (index : Nat) :
    cut.input index = cut.mass * (cut.cells.map fun c => c.weight index * c.mask).sum := by
  unfold Cut.input
  congr 1
  induction cut.cells with
  | nil => rfl
  | cons c cs ih => simp [addCell_eq, ih]

/-- The witness is in bounds and the cells partition the active lanes. -/
def Cut.valid (target : Nat) (cut : Cut n) : Bool :=
  cut.cells.all (Cell.valid cut.routes.length) &&
    checkPackedPartition target (cut.cells.map Cell.mask) 0

/-- Weight assigned to an offer before applying its wire map. -/
def Cut.source (bits : Nat) (cut : Cut n) (r : Nat) (y : Fin (2 ^ n)) : Nat :=
  cut.mass * (cut.cells.map fun c => c.weight r * (c.mask.testBit (2 ^ bits * y.val)).toNat).sum

private theorem Cut.input_encode (bits : Nat) (active : Fin (2 ^ n) → Bool)
    (cut : Cut n) (r : Nat)
    (h : cut.valid (encodeFin (2 ^ bits) fun x => (active x).toNat) = true) :
    cut.input r = encodeFin (2 ^ bits) (cut.source bits r) ∧
      ∀ y, cut.source bits r y ≤ 70 * cut.mass := by
  simp only [Cut.valid, Bool.and_eq_true, List.all_eq_true] at h
  have bounded (i : Fin cut.cells.length) : cut.cells[i.val].missed ≤ 6 := by
    have hv := h.1 _ (List.getElem_mem (l := cut.cells) i.isLt)
    simp only [Cell.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  let cell (i : Fin (cut.cells.map Cell.mask).length) :=
    cut.cells[i.val]'(by simpa using i.isLt)
  let coeff (i : Fin (cut.cells.map Cell.mask).length) := (cell i).weight r
  have result := cellWeights_encodeFin (pow_pos (by decide) _)
    active (cut.cells.map Cell.mask) coeff 70
    (fun i => Cell.weight_le _ _ (bounded ⟨i.val, by simpa using i.isLt⟩)) h.2
  have sumCells (f : Cell → Nat) :
      (∑ i, f (cell i)) = (cut.cells.map f).sum := by
    rw [← List.sum_ofFn]
    have eq : List.ofFn (fun i => f (cell i)) = cut.cells.map f := by
      apply List.ext_getElem
      · simp
      · intro i hi hj
        simp [cell]
    rw [eq]
  have enc := result.1
  have bounds := result.2
  simp only [coeff, List.getElem_map] at enc bounds
  change (∑ i, (cell i).weight r * (cell i).mask) =
    encodeFin (2 ^ bits) (fun j =>
      ∑ i, (cell i).weight r * ((cell i).mask.testBit (2 ^ bits * j.val)).toNat) at enc
  change ∀ j : Fin (2 ^ n),
    (∑ i, (cell i).weight r * ((cell i).mask.testBit (2 ^ bits * j.val)).toNat) ≤ 70 at bounds
  rw [sumCells (fun c => c.weight r * c.mask)] at enc
  have rhs : (fun j : Fin (2 ^ n) =>
      ∑ i, (cell i).weight r * ((cell i).mask.testBit (2 ^ bits * j.val)).toNat) =
      fun j => (cut.cells.map fun c => c.weight r * (c.mask.testBit (2 ^ bits * j.val)).toNat).sum := by
    funext j
    exact sumCells (fun c => c.weight r * (c.mask.testBit (2 ^ bits * j.val)).toNat)
  rw [rhs] at enc
  constructor
  · unfold Cut.source
    rw [Cut.input_eq, enc, encodeFin_mul]
  · intro y
    rw [Cut.source, Nat.mul_comm 70]
    apply Nat.mul_le_mul_left
    have h := bounds y
    rw [congrFun rhs y] at h
    exact h

def transport (bits : Nat) (wire : Fin (bits + n) → Nat)
    (swaps : List (Fin n × Fin n)) (row : Nat) : Nat :=
  preimageFieldsCached bits wire swaps row % (1 <<< (2 ^ bits * 2 ^ n))

private theorem transport_eq (bits : Nat) (wire : Fin (bits + n) → Nat)
    (hw : ∀ i, wire i = wireBitmap (bits + n) i.val)
    (swaps : List (Fin n × Fin n)) (row : Nat) :
    transport bits wire swaps row = permuteFields bits swaps row := by
  rw [transport, preimageFieldsCached_eq _ _ hw, permuteFields, Nat.shiftLeft_eq, Nat.one_mul]

/-- Packed row for one cut. -/
def Cut.output (bits : Nat) (wire : Fin (bits + n) → Nat) (cut : Cut n) : Nat :=
  (cut.routes.zipIdx.map fun (swaps, r) => transport bits wire swaps (cut.input r)).sum

/-- Contribution to the output histogram for a mask. -/
def Cut.count (bits : Nat) (cut : Cut n) (i : Fin (2 ^ n)) : Nat :=
  ∑ r : Fin cut.routes.length,
    cut.source bits r.val (Rubik.eval bitSwap cut.routes[r.val] (BitVec.ofFin i)).toFin

private theorem Cut.output_eq (bits : Nat) (wire : Fin (bits + n) → Nat)
    (hw : ∀ i, wire i = wireBitmap (bits + n) i.val)
    (active : Fin (2 ^ n) → Bool) (cut : Cut n)
    (h : cut.valid (encodeFin (2 ^ bits) fun x => (active x).toNat) = true)
    (cap : (70 * cut.mass) * cut.routes.length < 2 ^ (2 ^ bits)) :
    cut.output bits wire = encodeFin (2 ^ bits) (cut.count bits) := by
  have indices : (cut.routes.zipIdx.map fun (swaps, r) =>
      transport bits wire swaps (cut.input r)).sum =
    ∑ r : Fin cut.routes.length, transport bits wire cut.routes[r.val] (cut.input r.val) := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [Cut.output, indices]
  unfold Cut.count
  rw [encodeFin_sum]
  apply sum_congr rfl
  intro r _
  rw [transport_eq _ _ hw, (Cut.input_encode bits active cut r.val h).1]
  apply permuteFields_encodeFin
  intro i
  exact ((Cut.input_encode bits active cut r.val h).2 i).trans_lt
    ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt r.isLt)).trans_lt cap)

/-- A uniform per-lane cap, including the prefix multiplicities. -/
def batchCap (cuts : List (Cut n)) : Nat :=
  (cuts.map fun cut => (70 * cut.mass) * cut.routes.length).sum

/-- One active bit per digit, at the lanes of the specified Hamming weight. -/
def weightTarget (bits n weight : Nat) : Nat :=
  weightBitmap (bits + n) weight &&& spreadRows (2 ^ bits) (2 ^ n) 1

theorem weightTarget_eq (bits n weight : Nat) :
    weightTarget bits n weight =
      encodeFin (2 ^ bits) (fun x : Fin (2 ^ n) =>
        (decide ((BitVec.ofFin x).cpop.toNat = weight)).toNat) := by
  have positive : 0 < 2 ^ bits := pow_pos (by decide) _
  have small (x : Fin (2 ^ n)) :
      (decide ((BitVec.ofFin x).cpop.toNat = weight)).toNat < 2 ^ (2 ^ bits) := by
    have base : 1 < 2 ^ (2 ^ bits) := one_lt_pow₀ (by decide) (by omega)
    by_cases h : (BitVec.ofFin x).cpop.toNat = weight <;> simp [h, base]
  apply Nat.eq_of_testBit_eq
  intro k
  let i := k / (2 ^ bits)
  let j := k % (2 ^ bits)
  have hj : j < 2 ^ bits := Nat.mod_lt _ positive
  have hk : 2 ^ bits * i + j = k := by
    simpa only [i, j, Nat.add_comm] using Nat.mod_add_div k (2 ^ bits)
  rw [← hk, weightTarget, Nat.testBit_and, encodeFin_testBit _ _ small _ _ hj,
    spreadRows_eq positive, packRows_testBit _ _ _ _ hj, List.getElem?_replicate]
  by_cases hi : i < 2 ^ n
  · simp only [hi, ite_true, dite_true, Option.getD_some]
    by_cases hz : j = 0
    · rw [hz]
      let x := BitVec.ofFin (⟨i, hi⟩ : Fin (2 ^ n))
      have index : (appendLow x (0 : BitVec bits)).toNat = 2 ^ bits * i + 0 := by
        simp [appendLow_toNat, x]
      have pop : (appendLow x (0 : BitVec bits)).cpop.toNat = x.cpop.toNat := by
        simp [appendLow, BitVec.cpop_cast, BitVec.toNat_cpop_append]
      rw [← index, weightBitmap_testBit, pop]
      cases (decide (x.cpop.toNat = weight)) <;> rfl
    · have h1 : (1 : Nat).testBit j = false := by
        rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_false (Ne.symm hz)]
      simp only [h1, Bool.and_false]
      cases decide ((BitVec.ofFin (⟨i, hi⟩ : Fin (2 ^ n))).cpop.toNat = weight) <;>
        simp [h1]
  · simp [hi]

/-- Check valid partitions, absence of carries, and the packed histogram. -/
def check (bits : Nat) (wire : Fin (bits + n) → Nat) (target : Nat) (cuts : List (Cut n))
    (histogram : Nat) : Bool :=
  batchCap cuts < 2 ^ (2 ^ bits) &&
    cuts.all (Cut.valid target) &&
    (cuts.map (Cut.output bits wire)).sum == histogram

theorem check_sound (bits : Nat) (wire : Fin (bits + n) → Nat)
    (hw : ∀ i, wire i = wireBitmap (bits + n) i.val)
    (active : Fin (2 ^ n) → Bool) (cuts : List (Cut n)) (histogram : Nat)
    (h : check bits wire (encodeFin (2 ^ bits) fun x => (active x).toNat) cuts histogram = true)
    (i : Fin (2 ^ n)) :
    digit (2 ^ bits) i.val histogram = (cuts.map fun cut => cut.count bits i).sum := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have rem (cuts : List (Cut n)) (hv : ∀ c ∈ cuts,
      c.valid (encodeFin (2 ^ bits) fun x => (active x).toNat) = true)
      (hc : batchCap cuts < 2 ^ (2 ^ bits)) :
      (cuts.map (Cut.output bits wire)).sum =
        encodeFin (2 ^ bits) (fun i => (cuts.map fun cut => cut.count bits i).sum) ∧
      ∀ i, (cuts.map fun cut => cut.count bits i).sum ≤ batchCap cuts := by
    induction cuts with
    | nil => simp [encodeFin_zero, batchCap]
    | cons c cs ih =>
      have tailCap : batchCap cs < 2 ^ (2 ^ bits) := by
        simp only [batchCap, List.map_cons, List.sum_cons] at hc
        exact (Nat.le_add_left _ _).trans_lt hc
      have headCap : 70 * c.mass * c.routes.length < 2 ^ (2 ^ bits) := by
        simp only [batchCap, List.map_cons, List.sum_cons] at hc
        exact (Nat.le_add_right _ _).trans_lt hc
      have headValid := hv c (List.mem_cons_self ..)
      have tail := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc)) tailCap
      constructor
      · simp only [List.map_cons, List.sum_cons, Cut.output_eq bits wire hw active c headValid headCap,
          tail.1, encodeFin_add]
      · intro i
        simp only [batchCap, List.map_cons, List.sum_cons]
        apply Nat.add_le_add _ (tail.2 i)
        unfold Cut.count
        calc
          _ ≤ ∑ r : Fin c.routes.length, 70 * c.mass :=
            sum_le_sum fun j _ => (Cut.input_encode bits active c j.val headValid).2 _
          _ = _ := by simp [Nat.mul_comm]
  have replay := rem cuts h.1.2 h.1.1
  rw [← h.2, replay.1, digit_encodeFin]
  exact fun j => (replay.2 j).trans_lt h.1.1

/-- Assemble checked batches by proving the combined checker result from
their existing proofs. Only the cap and the sum of packed histograms need
to be checked at this step. -/
theorem add_batches_checked (bits : Nat) (wire : Fin (bits + n) → Nat)
    (target : Nat) (batches : List (List (Cut n) × Nat))
    (checked : batches.all (fun (cuts, histogram) => check bits wire target cuts histogram) = true)
    (cuts : List (Cut n)) (layout : cuts = batches.flatMap Prod.fst)
    (cap : batchCap cuts < 2 ^ (2 ^ bits))
    (histogram : Nat) (total : (batches.map Prod.snd).sum = histogram) :
    check bits wire target cuts histogram = true := by
  subst cuts
  have verified : ∀ b ∈ batches, check bits wire target b.1 b.2 = true :=
    List.all_eq_true.mp checked
  clear checked
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at verified ⊢
  refine ⟨⟨cap, ?_⟩, ?_⟩
  · simp only [List.all_eq_true, List.mem_flatMap] at verified ⊢
    rintro c ⟨b, hb, hc⟩
    exact (verified b hb).1.2 c hc
  · rw [← total]
    clear total cap histogram
    induction batches with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      rw [(verified b (List.mem_cons_self ..)).2,
        ih (fun c hc => verified c (List.mem_cons_of_mem _ hc))]

theorem add_batches_sound (bits : Nat) (wire : Fin (bits + n) → Nat)
    (hw : ∀ i, wire i = wireBitmap (bits + n) i.val)
    (active : Fin (2 ^ n) → Bool) (batches : List (List (Cut n) × Nat))
    (verified : ∀ b ∈ batches,
      check bits wire (encodeFin (2 ^ bits) fun x => (active x).toNat) b.1 b.2 = true)
    (cap : batchCap (batches.flatMap Prod.fst) < 2 ^ (2 ^ bits))
    (histogram : Nat) (total : (batches.map Prod.snd).sum = histogram) (i : Fin (2 ^ n)) :
    digit (2 ^ bits) i.val histogram =
      ((batches.flatMap Prod.fst).map fun cut => cut.count bits i).sum :=
  check_sound bits wire hw active _ histogram
    (add_batches_checked bits wire _ batches (List.all_eq_true.mpr verified) _ rfl cap histogram total) i

end Rubik.PackedDigits.OfferHistogram
