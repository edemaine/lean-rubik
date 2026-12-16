module

public import Rubik.FlatJointLookupRAM
public import Rubik.FlatJointAfterRAM
public import Rubik.FlatFourChoiceStageGeometryRAM
public import Rubik.RAMRegisterInit
public import Rubik.Slotnet61WidthRAM
import all Rubik.FlatFourChoiceEmitRAM
import Mathlib.Tactic

/-! The input and the fixed routing table occupy separate memory windows.
The descriptor, plane, and output windows are addressed from the dimension. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM Finset
open Rubik.Flat.FourChoice
open Cube.Slotnet61

def pitch (t m : ℕ) : ℕ := 1024 * (m + 1) ^ 2 + blockRows t * (m + 1)

def base (t m s : ℕ) : ℕ := Lookup.tableEnd t + s * pitch t m

abbrev raw (t m : ℕ) := base t m 0
abbrev planes (t m : ℕ) := base t m 1
abbrev flags (t m : ℕ) := base t m 2
abbrev desc (t m : ℕ) := base t m 3
abbrev scratch (t m : ℕ) := base t m 8
abbrev out (t m : ℕ) := base t m 9
abbrev limit (t m : ℕ) := base t m 10

theorem base_mono (t m : ℕ) {a b : ℕ} (h : a ≤ b) : base t m a ≤ base t m b :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem base_add (t m s : ℕ) : base t m s + pitch t m = base t m (s + 1) := by
  unfold base
  ring

theorem span {t m s a : ℕ} (h : a ≤ pitch t m) : base t m s + a ≤ base t m (s + 1) :=
  (Nat.add_le_add_left h _).trans_eq (base_add ..)

theorem span_poly {t m s a : ℕ} (h : a ≤ 1024 * (m + 1) ^ 2) :
    base t m s + a ≤ base t m (s + 1) :=
  span (h.trans (Nat.le_add_right ..))

theorem padded_below (t m : ℕ) : raw t m + (m + blockRows t) * m ≤ planes t m := by
  apply span
  unfold pitch
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  nlinarith

theorem table_below (t m : ℕ) : Lookup.tableEnd t ≤ planes t m := Nat.le_add_right ..

def wordWidth (t m : ℕ) : ℕ := 128 * ((limit t m + 2).log2 + 1)

private theorem limit_lt_pow (t m : ℕ) : limit t m + 2 < 2 ^ ((limit t m + 2).log2 + 1) :=
  (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)

theorem fits_poly {t m x : ℕ} (h : x ≤ (limit t m + 2) ^ 64) :
    Fits (wordWidth t m) x := by
  have ha : (limit t m + 2) ^ 64 < (2 ^ ((limit t m + 2).log2 + 1)) ^ 64 :=
    Nat.pow_lt_pow_left (limit_lt_pow t m) (by decide)
  unfold Fits wordWidth
  rw [← pow_mul] at ha
  exact (h.trans_lt ha).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem fits_addr {t m x : ℕ} (h : x ≤ limit t m) : Fits (wordWidth t m) x :=
  fits_poly (h.trans ((Nat.le_add_right ..).trans (Nat.le_self_pow (by decide) _)))

theorem width_le_log (t m : ℕ) : width t (unitFor t m) ≤ 9 * m.log2 := by
  have hh : blockBits t * unitFor t m ≤ m.log2 := by
    unfold unitFor integerWidthUnitFor
    rw [Nat.mul_comm]
    exact (Nat.div_mul_le_self ..).trans (Nat.sub_le ..)
  have he : width t (unitFor t m) ≤ 9 * (blockBits t * unitFor t m) := by
    unfold width blockRows blockBits
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t * unitFor t m) (by decide : 39864 ≤ 9 * 4907)
  exact he.trans (Nat.mul_le_mul_left _ hh)

theorem fits_pow {t m n : ℕ} (h : n ≤ 20 * (m.log2 + 1)) : Fits (wordWidth t m) (2 ^ n) := by
  have hm : m ≤ limit t m + 2 := by unfold limit base pitch; nlinarith
  have hlog : m.log2 ≤ (limit t m + 2).log2 := by
    simp only [Nat.log2_eq_log_two]
    exact Nat.log_mono_right hm
  unfold Fits wordWidth
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem wordWidth_log_bound (t m : ℕ) :
    wordWidth t m ≤ 128 * ((Lookup.tableEnd t + 20 * (1024 + blockRows t) + 3).log2 + 3) *
      (m.log2 + 1) := by
  let C := Lookup.tableEnd t + 20 * (1024 + blockRows t) + 3
  have hC : C < 2 ^ (C.log2 + 1) := (Nat.log2_lt (by unfold C; omega)).mp (Nat.lt_succ_self _)
  have hm : m + 1 ≤ 2 ^ (m.log2 + 1) := by
    by_cases hn : m = 0
    · simp [hn]
    · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have hp : limit t m + 2 ≤ C * (m + 1) ^ 2 := by
    unfold limit base pitch C
    have hh : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hb : blockRows t * (m + 1) ≤ blockRows t * (m + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
    nlinarith only [hb, Nat.mul_le_mul_left (Lookup.tableEnd t) hh, hh]
  have hpow : limit t m + 2 < 2 ^ (C.log2 + 1 + 2 * (m.log2 + 1)) := by
    rw [pow_add, Nat.mul_comm 2, pow_mul]
    exact hp.trans_lt (Nat.mul_lt_mul_of_lt_of_le hC (Nat.pow_le_pow_left hm _) (by positivity))
  have hlog := (Nat.log2_lt (show limit t m + 2 ≠ 0 by omega)).mpr hpow
  unfold wordWidth
  change _ ≤ 128 * (C.log2 + 3) * (m.log2 + 1)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith

end Rubik.Flat.JointRouting.SolverRAM
