module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Apply stages of disjoint swaps independently to equal-width bitmap rows. -/

@[expose] public section

namespace Rubik.Network

structure BitRouteStage where
  distance : Nat
  lower : Nat

def BitRouteStage.valid (s : BitRouteStage) : Bool :=
  (s.lower &&& (s.lower <<< s.distance)) == 0

def BitRouteStage.pull (s : BitRouteStage) (i : Nat) : Nat :=
  if s.lower.testBit i then i + s.distance
  else if s.distance ≤ i && s.lower.testBit (i - s.distance) then i - s.distance else i

def routeIndex (stages : List BitRouteStage) (i : Nat) : Nat :=
  stages.foldr (fun s j => s.pull j) i

/-- Place each input in a fixed-width lane, least significant lane first. -/
def packRows (width : Nat) (rows : List Nat) : Nat :=
  rows.foldr (fun row rest => row % (2 ^ width) ||| (rest <<< width)) 0

theorem packRows_testBit (width : Nat) (rows : List Nat) (k j : Nat) (hj : j < width) :
    (packRows width rows).testBit (width * k + j) = (rows[k]?.getD 0).testBit j := by
  induction rows generalizing k with
  | nil => simp [packRows]
  | cons row rows ih =>
    cases k with
    | zero =>
      simp [packRows, Nat.testBit_shiftLeft, Nat.not_le.mpr hj, hj]
    | succ k =>
      have he : width * (k + 1) + j - width = width * k + j := by
        rw [Nat.mul_succ]
        omega
      have hl : width ≤ width * (k + 1) + j := by
        rw [Nat.mul_succ]
        omega
      change ((row % 2 ^ width) ||| (packRows width rows <<< width)).testBit
        (width * (k + 1) + j) = (rows[k]?.getD 0).testBit j
      simp [Nat.testBit_shiftLeft, Nat.not_lt.mpr hl, hl, he, ih]

private theorem packRows_cons_add (width row : Nat) (rest : List Nat) :
    packRows width (row :: rest) = row % 2 ^ width + packRows width rest * 2 ^ width := by
  change (row % 2 ^ width ||| (packRows width rest <<< width)) = _
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.shiftLeft_eq, Nat.add_comm]

private theorem repeatedOnes_product {width : Nat} (hw : 0 < width) (count : Nat) :
    packRows width (List.replicate count 1) * (2 ^ width - 1) = (2 ^ width) ^ count - 1 := by
  induction count with
  | zero => simp [packRows]
  | succ count ih =>
    rw [List.replicate_succ, packRows_cons_add, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
    calc
      (1 + packRows width (List.replicate count 1) * 2 ^ width) * (2 ^ width - 1) =
          (2 ^ width - 1) + (packRows width (List.replicate count 1) * (2 ^ width - 1)) * 2 ^ width := by ring
      _ = (2 ^ width) ^ (count + 1) - 1 := by
        rw [ih, pow_succ]
        have h : ((2 ^ width) ^ count - 1) * 2 ^ width + 2 ^ width =
              (2 ^ width) ^ count * 2 ^ width := by
          calc
            ((2 ^ width) ^ count - 1) * 2 ^ width + 2 ^ width =
                (((2 ^ width) ^ count - 1) + 1) * 2 ^ width := by rw [Nat.add_mul, Nat.one_mul]
            _ = _ := by rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.two_pow_pos _))]
        have hp := Nat.two_pow_pos width
        omega

private theorem packRows_replicate_eq {width : Nat} (hw : 0 < width) (count mask : Nat) :
    packRows width (List.replicate count mask) =
      (mask % 2 ^ width) * packRows width (List.replicate count 1) := by
  induction count with
  | zero => simp [packRows]
  | succ count ih =>
    simp only [List.replicate_succ, packRows_cons_add, ih, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]
    ring

/-- Use a geometric sum to place the same mask in every lane. -/
def spreadRows (width count mask : Nat) : Nat :=
  (mask % 2 ^ width) * (((2 ^ width) ^ count - 1) / (2 ^ width - 1))

private theorem spreadRows_eq {width : Nat} (hw : 0 < width) (count mask : Nat) :
    spreadRows width count mask = packRows width (List.replicate count mask) := by
  have h := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  rw [spreadRows, ← repeatedOnes_product hw, Nat.mul_div_cancel _ (by omega)]
  exact (packRows_replicate_eq hw count mask).symm

/-- Apply the same stage independently to all packed rows. -/
def applyRowsStage (width count : Nat) (s : BitRouteStage) (bits : Nat) : Nat :=
  let low := spreadRows width count s.lower
  let high := spreadRows width count (s.lower <<< s.distance)
  bits ^^^ ((bits ^^^ (bits >>> s.distance)) &&& low) ^^^
    (((bits <<< s.distance) ^^^ bits) &&& high)

theorem spreadRows_testBit (width count mask k j : Nat) (hk : k < count) (hj : j < width) :
    (spreadRows width count mask).testBit (width * k + j) = mask.testBit j := by
  rw [spreadRows_eq (by omega), packRows_testBit width _ k j hj]
  simp [hk]

private theorem BitRouteStage.pull_lt (s : BitRouteStage) {width j : Nat} (hj : j < width)
    (hw : (s.lower <<< s.distance) < 2 ^ width) : s.pull j < width := by
  unfold BitRouteStage.pull
  split
  · rename_i h
    by_contra! hn
    have hu := Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hn))
    simp [Nat.testBit_shiftLeft, show s.distance ≤ j + s.distance by omega, h] at hu
  · split <;> omega

private theorem applyRowsStage_testBit (width count : Nat) (s : BitRouteStage)
    (hs : s.valid = true)
    (bits k j : Nat) (hk : k < count) (hj : j < width) :
    (applyRowsStage width count s bits).testBit (width * k + j) =
      bits.testBit (width * k + s.pull j) := by
  simp only [applyRowsStage, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  simp only [spreadRows_testBit _ _ _ _ _ hk hj]
  by_cases hl : s.lower.testBit j = true
  · have hs' : (s.lower &&& (s.lower <<< s.distance)) = 0 := beq_iff_eq.mp hs
    have hd := congrArg (fun b : Nat => b.testBit j) hs'
    have hu : (s.lower <<< s.distance).testBit j = false := by
      simpa only [Nat.testBit_and, Nat.zero_testBit, hl, Bool.true_and] using hd
    simp only [BitRouteStage.pull, hl, ite_true, hu, Bool.and_true, Bool.and_false, Bool.xor_false]
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    congr 1
    omega
  · have hl' : s.lower.testBit j = false := Bool.eq_false_iff.mpr hl
    by_cases hu : (s.lower <<< s.distance).testBit j = true
    · obtain ⟨hd, hprev⟩ : s.distance ≤ j ∧ s.lower.testBit (j - s.distance) = true := by
        simpa only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] using hu
      have hfull : s.distance ≤ width * k + j := by omega
      have he : width * k + j - s.distance = width * k + (j - s.distance) := by omega
      simp only [BitRouteStage.pull, hl', Bool.false_eq_true, ite_false, hd, hprev, decide_true,
        Bool.true_and, ite_true, Bool.and_false, Bool.xor_false, hu, Bool.and_true, hfull, he]
      rw [Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
    · have hu' : (s.lower <<< s.distance).testBit j = false := Bool.eq_false_iff.mpr hu
      have he : (decide (s.distance ≤ j) && s.lower.testBit (j - s.distance)) = false := by
        simpa only [Nat.testBit_shiftLeft] using hu'
      simp only [BitRouteStage.pull, hl', Bool.false_eq_true, ite_false, he,
        hu', Bool.and_false, Bool.xor_false]

def applyRowsRoute (width count : Nat) (stages : List BitRouteStage) (bits : Nat) : Nat :=
  stages.foldl (fun acc s => applyRowsStage width count s acc) bits

private theorem routeIndex_lt (width : Nat) (stages : List BitRouteStage)
    (hw : ∀ s ∈ stages, (s.lower <<< s.distance) < 2 ^ width)
    (i : Nat) (hi : i < width) : routeIndex stages i < width := by
  induction stages with
  | nil => exact hi
  | cons s stages ih =>
    change s.pull (routeIndex stages i) < width
    exact s.pull_lt (ih fun t ht => hw t (List.mem_cons_of_mem _ ht)) (hw s List.mem_cons_self)

theorem applyRowsRoute_testBit (width count : Nat) (stages : List BitRouteStage)
    (hs : ∀ s ∈ stages, s.valid = true) (hw : ∀ s ∈ stages, (s.lower <<< s.distance) < 2 ^ width)
    (bits k j : Nat) (hk : k < count) (hj : j < width) :
    (applyRowsRoute width count stages bits).testBit (width * k + j) =
      bits.testBit (width * k + routeIndex stages j) := by
  induction stages generalizing bits with
  | nil => rfl
  | cons s stages ih =>
    have hs' (t : BitRouteStage) (ht : t ∈ stages) := hs t (List.mem_cons_of_mem _ ht)
    have hw' (t : BitRouteStage) (ht : t ∈ stages) := hw t (List.mem_cons_of_mem _ ht)
    simp only [applyRowsRoute, List.foldl_cons]
    rw [← applyRowsRoute, ih hs' hw', applyRowsStage_testBit width count s
      (hs s List.mem_cons_self) _ _ _ hk (routeIndex_lt width stages hw' j hj)]
    rfl

end Rubik.Network
