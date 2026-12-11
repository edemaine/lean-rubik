module

public import Rubik.FlatFourChoiceOddRAM
public import Rubik.FlatFourChoiceRouteGeometryRAM
public import Rubik.FlatFourChoiceLinearGeometryRAM
public import Rubik.FlatFourChoiceStageGeometryRAM
import all Rubik.Slotnet61Asymptotics
import Mathlib.Tactic

/-! Use a common memory layout for even and odd inputs. Fixed tables
occupy a constant prefix and mutable arrays and geometry records have
disjoint quadratic-size regions. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM BlockTable

attribute [local irreducible] blockSize

def flagTable : ℕ := 1
def tagTable : ℕ := 2305
def allowedTable : ℕ := 3073
def identityTable : ℕ := 3138
def planeTable : ℕ := 3202
def maskTable : ℕ := 4096
def routeTable : ℕ := maskTable + 65536 ^ blockSize
def oddTable : ℕ := routeTable + 1024
def fixedEnd : ℕ := routeTable + 4096
attribute [local irreducible] fixedEnd

def pitch (m : ℕ) : ℕ := 1024 * (m + 1) ^ 2 + 3 * blockSize

def base (m k : ℕ) : ℕ := fixedEnd + k * pitch m

theorem base_add (m k : ℕ) : base m (k + 1) = base m k + pitch m := by unfold base; ring

theorem base_mono (m : ℕ) : Monotone (base m) := fun _ _ h =>
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem span_le {m s t len : ℕ} (h : s < t) (hl : len ≤ pitch m) :
    base m s + len ≤ base m t := by
  calc
    _ ≤ base m s + pitch m := Nat.add_le_add_left hl _
    _ = base m (s + 1) := (base_add ..).symm
    _ ≤ _ := base_mono m h

def rows (m : ℕ) : RowGeometryRAM.Layout :=
  ⟨base m 0, base m 10, base m 11, base m 26, base m 26 + m, base m 25,
    flagTable, base m 13, base m 24⟩

def linear (m : ℕ) : LinearGeometryRAM.Layout :=
  ⟨rows m, base m 9, base m 27, tagTable, base m 30, base m 31, planeTable⟩

def column (m : ℕ) : RouteGeometryRAM.Layout :=
  ⟨base m 27, base m 28, base m 29, base m 30, identityTable, allowedTable, maskTable, routeTable⟩

def prep (m u : ℕ) : PrepRAM.Layout m u :=
  ⟨base m 8, base m 24, base m 25, base m 26,
    fun t => base m 9 + StageRAM.firstRow m (wide u) t.val * 14,
    fun t i => RowGeometryRAM.layout (rows m) m u ((PrepRAM.StripRows m u t).get i).val⟩

def routes (m u : ℕ) : CoreRAM.Layout m u :=
  ⟨prep m u, base m 14, base m 0, base m 27, tagTable, base m 15, base m 28,
    base m 30, RouteGeometryRAM.routeLayout (column m), base m 16, base m 31, planeTable⟩

def moves (m output : ℕ) : EmitRAM.Layout :=
  ⟨⟨base m 24, base m 7, 0⟩, base m 20, base m 21, base m 17, base m 18, base m 19,
    base m 31, base m 32, output⟩

def even (m u : ℕ) : EvenRAM.Layout m u := ⟨routes m u, moves m (base m 33)⟩

def odd (m u : ℕ) : Odd.FourChoiceRAM.SolverRAM.Layout m u :=
  ⟨⟨base m 1, base m 4, base m 5, base m 7, oddTable, base m 0⟩,
    routes m u, ⟨base m 6, base m 2, base m 3, base m 7, 0⟩,
    fun p => base m (22 + p.toNat), base m 33, moves m⟩

def limit (m : ℕ) : ℕ := base m 40 + 159871

def logBound (m : ℕ) : ℕ := m.log2 + 1

def constantBits : ℕ := 16 * blockSize + 17

def wordWidth (m : ℕ) : ℕ := 256 * (constantBits + 2 * logBound m) + 32 * logBound m

theorem wide_le_log (m : ℕ) : wide (Cube.Slotnet61.integerWidthUnitFor 100000 m) ≤ 2 * m.log2 := by
  let x := m.log2 - 2 * ((m.log2 + 1).log2 + 1)
  have h := Nat.div_mul_le_self x 100000
  have hx : x ≤ m.log2 := Nat.sub_le ..
  change 159871 * (x / 100000) ≤ _
  omega

private theorem dimensions_pow_lt {m : ℕ} (hm : 0 < m) (F B cb : ℕ)
    (hC : F + 120 * B + 262144 < 2 ^ cb) :
    F + 40 * (1024 * (m + 1) ^ 2 + 3 * B) + 159871 + 2 <
      2 ^ (cb + 2 * logBound m) := by
  have hlog : m + 1 ≤ 2 ^ logBound m :=
    (Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _)
  let C := F + 120 * B + 262144
  have hv : 0 < (m + 1) ^ 2 := by positivity
  calc
    _ ≤ C * (m + 1) ^ 2 := by
      let D := F + 120 * B + 159871 + 2
      have he : F + 40 * (1024 * (m + 1) ^ 2 + 3 * B) + 159871 + 2 = D + 40960 * (m + 1) ^ 2 := by
        unfold D
        ring
      have hv' : D ≤ D * (m + 1) ^ 2 := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left D hv
      rw [he]
      calc
        _ ≤ D * (m + 1) ^ 2 + 40960 * (m + 1) ^ 2 := Nat.add_le_add_right hv' _
        _ = (D + 40960) * (m + 1) ^ 2 := (Nat.add_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C D; omega)
    _ < 2 ^ cb * (m + 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hC hv
    _ ≤ 2 ^ cb * (2 ^ logBound m) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
    _ = 2 ^ cb * 2 ^ (2 * logBound m) := by
      rw [Nat.mul_comm 2 (logBound m), Nat.pow_mul]
    _ = 2 ^ (cb + 2 * logBound m) := (Nat.pow_add ..).symm

private theorem constant_bound (B : ℕ) (hB : 512 ≤ B) :
    8192 + 65536 ^ B + 120 * B + 262144 < 2 ^ (16 * B + 17) := by
  have hpow : 65536 ^ B = 2 ^ (16 * B) := by rw [Nat.pow_mul]
  rw [hpow, Nat.pow_add]
  have hlen : B + 10 ≤ 16 * B := by omega
  have hbase : B + 1 ≤ 2 ^ B := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hh : 1024 * (B + 1) ≤ 2 ^ (16 * B) := by
    calc
      _ ≤ 1024 * 2 ^ B := Nat.mul_le_mul_left _ hbase
      _ = 2 ^ (B + 10) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hlen
  change _ < 2 ^ (16 * B) * 131072
  omega

private theorem base_pow_lt {m : ℕ} (hm : 0 < m) :
    limit m + 2 < 2 ^ (constantBits + 2 * logBound m) := by
  unfold limit base pitch
  apply dimensions_pow_lt hm
  have hb : 512 ≤ blockSize := by unfold blockSize; decide
  have he : fixedEnd + 120 * blockSize + 262144 =
      8192 + 65536 ^ blockSize + 120 * blockSize + 262144 := by
    unfold fixedEnd routeTable maskTable
    omega
  rw [he]
  exact constant_bound _ hb

theorem geometry_fits {m : ℕ} (hm : 0 < m) : Fits (wordWidth m) ((limit m + 2) ^ 256) := by
  rw [fits_iff]
  calc
    _ < (2 ^ (constantBits + 2 * logBound m)) ^ 256 :=
      Nat.pow_lt_pow_left (base_pow_lt hm) (by decide)
    _ ≤ _ := by rw [← Nat.pow_mul]; apply Nat.pow_le_pow_right (by decide); unfold wordWidth; omega

theorem addr_fits {m a : ℕ} (hm : 0 < m) (ha : a ≤ limit m) : Fits (wordWidth m) a :=
  (geometry_fits hm).of_le (ha.trans ((Nat.le_add_right ..).trans (Nat.le_self_pow (by decide) _)))

theorem tail_fits (m : ℕ) :
    Fits (wordWidth m) (12 + 12 ^ wide (Cube.Slotnet61.integerWidthUnitFor 100000 m)) := by
  let w := wide (Cube.Slotnet61.integerWidthUnitFor 100000 m)
  have hw : w ≤ 2 * m.log2 := wide_le_log m
  have he : 12 ^ w ≤ 2 ^ (4 * w) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide : 12 ≤ 2 ^ 4) _
  have hlog : 4 * w + 4 < wordWidth m := by unfold wordWidth logBound; omega
  have hpow' : 12 + 2 ^ (4 * w) ≤ 2 ^ (4 * w + 4) := by
    rw [Nat.pow_add]
    have hpos : 1 ≤ 2 ^ (4 * w) := pow_pos (by decide : 0 < (2 : ℕ)) _
    omega
  rw [fits_iff]
  exact ((Nat.add_le_add_left he _).trans hpow').trans_lt (Nat.pow_lt_pow_right (by decide) hlog)

end Rubik.Flat.FourChoice.RAMLayout
