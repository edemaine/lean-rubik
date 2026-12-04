module

public import Rubik.PackedPlaneCounts
import Mathlib.Tactic

/-! Arithmetic on the small numbers stored at the lanes of a bit-plane table. -/

@[expose] public section

namespace Rubik.PackedDigits

theorem planeCount_append (lane : Nat) (low high : List Nat) :
    planeCount lane (low ++ high) = planeCount lane low + 2 ^ low.length * planeCount lane high := by
  induction low with
  | nil => simp [planeCount]
  | cons bit rest ih => simp only [List.cons_append, planeCount, ih, List.length_cons, pow_succ]; ring

theorem planeCount_testBit (lane digit : Nat) (data : List Nat) :
    (planeCount lane data).testBit digit = ((data[digit]?).getD 0).testBit lane := by
  induction data generalizing digit with
  | nil => simp [planeCount]
  | cons head rest ih =>
    rw [planeCount, Nat.add_comm, ← Nat.bit_val]
    cases digit with
    | zero => simp only [Nat.testBit_bit_zero, List.getElem?_cons_zero, Option.getD_some]
    | succ d => simpa only [Nat.testBit_bit_succ, List.getElem?_cons_succ] using ih d

/-- A column table reads the numeric key if every wire reads its bit. -/
theorem planeCount_ofFn (lane : Nat) {width value : Nat} (columns : Fin width → Nat)
    (bound : value < 2 ^ width)
    (read : ∀ j, (columns j).testBit lane = value.testBit j.val) :
    planeCount lane (List.ofFn columns) = value := by
  apply Nat.eq_of_testBit_eq
  intro digit
  rw [planeCount_testBit, List.getElem?_ofFn]
  split
  · exact read _
  · rename_i large
    simp only [Option.getD_none, Nat.zero_testBit]
    exact (Nat.testBit_lt_two_pow (bound.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt large)))).symm

/-- Keep exactly the specified number of low digits, padding with zeros. -/
def lowPlanes : Nat → List Nat → List Nat
  | 0, _ => []
  | width + 1, [] => 0 :: lowPlanes width []
  | width + 1, bit :: rest => bit :: lowPlanes width rest

theorem lowPlanes_length (width : Nat) (data : List Nat) :
    (lowPlanes width data).length = width := by
  induction width generalizing data with
  | zero => rfl
  | succ width ih => cases data <;> simp [lowPlanes, ih]

theorem planeCount_lowPlanes (lane width : Nat) (data : List Nat) :
    planeCount lane (lowPlanes width data) = planeCount lane data % 2 ^ width := by
  induction width generalizing data with
  | zero => rw [lowPlanes, planeCount, pow_zero, Nat.mod_one]
  | succ width ih =>
    cases data with
    | nil => simp [lowPlanes, planeCount, ih]
    | cons bit tail =>
      let h := 2 ^ width
      let low := (bit.testBit lane).toNat
      let high := planeCount lane tail
      have hb : low ≤ 1 := by cases hbit : bit.testBit lane <;> simp [low, hbit]
      have hp : 0 < h := Nat.two_pow_pos _
      have mod := Nat.mod_lt high hp
      have candidate : low + 2 * (high % h) < h * 2 := by omega
      have split : low + 2 * high = (low + 2 * (high % h)) + (high / h) * (h * 2) := by
        conv_lhs => rw [← Nat.mod_add_div high h]
        ring
      simp only [lowPlanes, planeCount, ih, pow_succ]
      change low + 2 * (high % h) = (low + 2 * high) % (h * 2)
      rw [split, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt candidate]

private theorem flip_count (lane active : Nat) (data : List Nat) (ha : active.testBit lane = true) :
    planeCount lane (data.map (· ^^^ active)) = 2 ^ data.length - 1 - planeCount lane data := by
  induction data with
  | nil => simp [planeCount]
  | cons bit rest ih =>
    have bound : planeCount lane rest < 2 ^ rest.length := by
      clear ih
      induction rest with
      | nil => simp [planeCount]
      | cons head rest ih =>
        simp only [planeCount, List.length_cons, pow_succ, Nat.mul_two]
        cases head.testBit lane <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    simp only [List.map_cons, planeCount, Nat.testBit_xor, ha, ih, List.length_cons, pow_succ, Nat.mul_two]
    cases bit.testBit lane <;> simp <;> omega

/-- Subtract using a complement and one carry, with a fixed digit width. -/
def subtractPlanes (digits active : Nat) (a b : List Nat) : List Nat :=
  lowPlanes digits (addPlaneCounts active a ((lowPlanes digits b).map (· ^^^ active)))

theorem planeCount_subtractPlanes (digits active lane : Nat) (a b : List Nat)
    (ha : active.testBit lane = true) (bound : planeCount lane a < 2 ^ digits)
    (hle : planeCount lane b ≤ planeCount lane a) :
    planeCount lane (subtractPlanes digits active a b) = planeCount lane a - planeCount lane b := by
  have hp : 0 < 2 ^ digits := Nat.two_pow_pos _
  have hb := lt_of_le_of_lt hle bound
  simp only [subtractPlanes, planeCount_lowPlanes, planeCount_addPlaneCounts, ha, Bool.toNat_true,
    flip_count lane active _ ha, lowPlanes_length, Nat.mod_eq_of_lt hb]
  have eq : 1 + planeCount lane a + (2 ^ digits - 1 - planeCount lane b) =
      (planeCount lane a - planeCount lane b) + 2 ^ digits := by omega
  rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) bound)]

/-- Value of a little-endian list of scalar digits. -/
def scalarDigits : List Bool → Nat
  | [] => 0
  | bit :: rest => bit.toNat + 2 * scalarDigits rest

/-- Multiply a packed table by one scalar given by its binary digits. -/
def scalePlanes (data : List Nat) : List Bool → List Nat
  | [] => []
  | bit :: rest =>
    let doubled := 0 :: scalePlanes data rest
    if bit then addPlaneCounts 0 data doubled else doubled

theorem planeCount_scalePlanes (lane : Nat) (data : List Nat) (digits : List Bool) :
    planeCount lane (scalePlanes data digits) = scalarDigits digits * planeCount lane data := by
  induction digits with
  | nil => simp [scalePlanes, scalarDigits, planeCount]
  | cons bit rest ih =>
    cases bit <;>
      simp [scalePlanes, scalarDigits, planeCount_addPlaneCounts, planeCount, ih,
        Nat.add_mul, Nat.mul_assoc]

/-- Return the equal and greater lanes for a scalar comparison. -/
def comparePlanes (active : Nat) : List Nat → Nat → Nat × Nat
  | [], value => (if value = 0 then active else 0, 0)
  | bit :: rest, value =>
    let (same, greater) := comparePlanes active rest (value >>> 1)
    if value.testBit 0 then (same &&& bit, greater)
    else (same ^^^ (same &&& bit), greater ||| (same &&& bit))

theorem comparePlanes_testBit (active : Nat) (data : List Nat) (value lane : Nat) :
    let flags := comparePlanes active data value
    flags.1.testBit lane = (active.testBit lane && decide (planeCount lane data = value)) ∧
    flags.2.testBit lane = (active.testBit lane && decide (value < planeCount lane data)) := by
  induction data generalizing value with
  | nil => by_cases h : value = 0 <;> simp [comparePlanes, planeCount, h, eq_comm]
  | cons bit rest ih =>
    have scalar : value = (value.testBit 0).toNat + 2 * (value >>> 1) := by
      rw [Nat.testBit_zero, Nat.shiftRight_one]
      by_cases h : value % 2 = 1 <;> simp [h] <;> omega
    obtain ⟨equal, greater⟩ := ih (value >>> 1)
    simp only [comparePlanes, planeCount]
    split
    · rename_i on
      have he : (bit.testBit lane).toNat + 2 * planeCount lane rest = value ↔
          planeCount lane rest = value >>> 1 ∧ bit.testBit lane = true := by
        simp only [on, Bool.toNat_true] at scalar
        cases read : bit.testBit lane <;> simp [read] <;> omega
      have hg : value < (bit.testBit lane).toNat + 2 * planeCount lane rest ↔
          value >>> 1 < planeCount lane rest := by
        simp only [on, Bool.toNat_true] at scalar
        cases read : bit.testBit lane <;> simp [read] <;> omega
      simp only [Nat.testBit_and, equal, greater, he, hg, Bool.and_assoc]
      by_cases h : planeCount lane rest = value >>> 1 <;>
        cases read : bit.testBit lane <;> simp [h, read]
    · rename_i off
      have low := Bool.eq_false_iff.mpr off
      have he : (bit.testBit lane).toNat + 2 * planeCount lane rest = value ↔
          planeCount lane rest = value >>> 1 ∧ bit.testBit lane = false := by
        simp only [low, Bool.toNat_false, Nat.zero_add] at scalar
        cases read : bit.testBit lane <;> simp [read] <;> omega
      have hg : value < (bit.testBit lane).toNat + 2 * planeCount lane rest ↔
          value >>> 1 < planeCount lane rest ∨
            (planeCount lane rest = value >>> 1 ∧ bit.testBit lane = true) := by
        simp only [low, Bool.toNat_false, Nat.zero_add] at scalar
        cases read : bit.testBit lane <;> simp [read] <;> omega
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, equal, greater, he, hg]
      cases active.testBit lane <;> cases read : bit.testBit lane <;> simp [read]

end Rubik.PackedDigits
