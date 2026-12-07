module

public import Rubik.Slotnet61LookaheadLayout
import all Rubik.Slotnet61LookaheadSortTime
import Mathlib.Tactic

/-! Quadratic operation count and logarithmic word width for the lookahead core. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Core

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def sortCoeff : ℕ := 183 * ((15000 + 2) * 37 + 5)
def gridCoeff : ℕ := sortCoeff + 1525000

theorem gridTime_le {m d raw floor : ℕ} (hd : d ≤ m)
    (hu : 0 < integerWidthUnitFor 90112 (m + 1))
    (hW : 0 < (176 * integerWidthUnit (m + 1)) ^ 2)
    (hSort : gridSortTimeFor (fun i => blockWidth i (integerWidthUnitFor 90112 (m + 1)))
      ((176 * integerWidthUnit (m + 1)) ^ 2) (activeDepths m d) ≤ sortCoeff * (m + 1) ^ 2) :
    gridTime (allocate m d raw floor) hd ≤ gridCoeff * (m + 1) ^ 2 := by
  let l := allocate m d raw floor
  have h := GridRAM.time_le l.grid hd hu hW
  change gridTime l hd + 2 ≤
    gridSortTimeFor (fun i => blockWidth i l.unit) l.width (activeDepths m d) +
      1525000 * (m + 1) ^ 2 + 2 at h
  change gridSortTimeFor (fun i => blockWidth i l.unit) l.width (activeDepths m d) ≤
    sortCoeff * (m + 1) ^ 2 at hSort
  change gridTime l hd ≤ _
  unfold gridCoeff
  rw [Nat.add_mul]
  omega

def timeCoeff : ℕ :=
  (30744 * letters ^ 2 + (37 * letters + 14) * (122 * letters) + 204) + (11 * letters + 36) + 6 +
    gridCoeff + 2532 + 7

theorem time_le (l : CoreRAM.Layout) (hd : l.active ≤ l.side)
    (hg : gridTime l hd ≤ gridCoeff * (l.side + 1) ^ 2) :
    time l hd ≤ timeCoeff * (l.side + 1) ^ 2 := by
  have hchoose := ChooseRoutes.time_le l.side
  have hsq : l.side * l.side ≤ (l.side + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hrep := Nat.mul_le_mul_left 2532 hsq
  have hsmall : 7 ≤ 7 * (l.side + 1) ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
  unfold time timeCoeff
  simp only [Nat.add_mul]
  simp only [Nat.add_mul] at hchoose
  omega

def extraWords : ℕ := OrbitLookup.tableLength + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
  (letters + 612) + (122 * letters ^ 2) * DepthPass.SelectorInit.registers.length + 305 * 100 + 7 +
  SelectorLayout.layoutWordsConstant +
  8 + gridCoeff + 144 + 18 + 1 + 1 + 246

attribute [local irreducible] extraWords

theorem nat_fits_at_log (n : ℕ) : n < 2 ^ (n.log2 + 1) := by
  by_cases he : n = 0
  · simp [he]
  · exact (Nat.log2_lt he).mp (Nat.lt_succ_self _)

theorem wordLimit_le {m d raw floor : ℕ} (hd : d ≤ m) (ht : gridTime (allocate m d raw floor) hd ≤ gridCoeff * (m + 1) ^ 2) :
    wordLimit (allocate m d raw floor) hd ≤ floor + extraWords * (m + 1) ^ 2 := by
  let l := allocate m d raw floor
  let sq := (m + 1) ^ 2
  change wordLimit l hd ≤ floor + extraWords * sq
  have hp : 0 < sq := pow_pos (Nat.succ_pos _) _
  have hm : m ≤ sq := (Nat.le_succ m).trans (by unfold sq; rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hms : m * m ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hmix : (m + 1) * m ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hside : m + 1 ≤ sq := by unfold sq; rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hS : (122 * letters ^ 2 * m ^ 2) * DepthPass.SelectorInit.registers.length ≤
      ((122 * letters ^ 2) * DepthPass.SelectorInit.registers.length) * sq := by
    exact (show _ = ((122 * letters ^ 2) * DepthPass.SelectorInit.registers.length) * (m * m) by ring).le.trans
      (Nat.mul_le_mul_left _ hms)
  have hG : (305 * (m + 1)) * GridHeaders.registers.length ≤ (305 * 100) * sq := by
    calc
      _ ≤ (305 * sq) * 100 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hside) GridHeaders.registers_length
      _ = _ := by ring
  have hR : (m * m) * TablePacketStream.registers.length ≤ 7 * sq := by
    change (m * m) * 7 ≤ _
    rw [Nat.mul_comm _ 7]
    exact Nat.mul_le_mul_left _ hms
  have hScratch : CoreRAM.setupScratchWords m ≤ (letters + 612) * sq := by
    unfold CoreRAM.setupScratchWords
    simp only [Nat.add_mul]
    have hLetters := Nat.le_mul_of_pos_right letters hp
    omega
  have hO : l.origin ≤ floor + (OrbitLookup.tableLength + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
      (letters + 612) + (122 * letters ^ 2) * DepthPass.SelectorInit.registers.length + 305 * 100 + 7) * sq := by
    change floor + OrbitLookup.tableLength + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
      CoreRAM.setupScratchWords m + (122 * letters ^ 2 * m ^ 2) * DepthPass.SelectorInit.registers.length +
      (305 * (m + 1)) * GridHeaders.registers.length +
      (m * m) * TablePacketStream.registers.length ≤ _
    have hFixed := Nat.le_mul_of_pos_right (OrbitLookup.tableLength + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords) hp
    simp only [Nat.add_mul] at hFixed hScratch ⊢
    omega
  have hM : l.grid.masks ≤ l.origin + SelectorLayout.layoutWordsConstant * sq := SelectorLayout.wordLimit_le l.origin m
  have hOut : l.output ≤ l.grid.masks + 8 * sq := by
    change l.grid.masks + (m + 1) * m + m * m + 2 * m + m ≤ _
    omega
  have ht' : gridTime l hd ≤ gridCoeff * sq := ht
  have hconstant := Nat.le_mul_of_pos_right 246 hp
  have hW : l.width ≤ sq := by
    change (176 * integerWidthUnit (m + 1)) ^ 2 ≤ (m + 1) ^ 2
    exact Nat.pow_le_pow_left ((integerWidthUnit_le _).trans (by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self ..)) _
  change l.output + gridTime l hd + 144 * (m * m) + 18 * (m + 1) + m + l.width + 246 ≤ _
  unfold extraWords
  simp only [Nat.add_mul] at hO ⊢
  omega

theorem logarithmic_width {m d raw floor prior : ℕ} (hd : d ≤ m) (hfloor : Fits prior floor) (ht : gridTime (allocate m d raw floor) hd ≤ gridCoeff * (m + 1) ^ 2) :
    wordWidth (allocate m d raw floor) hd prior ≤
      prior + extraWords.log2 + 179200000265 * ((m + 1).log2 + 1) + 3 := by
  let l := allocate m d raw floor
  let bits := (m + 1).log2 + 1
  let W := prior + extraWords.log2 + 179200000265 * bits + 3
  change wordWidth l hd prior ≤ W
  have hsize : wordLimit l hd ≤ floor + extraWords * (m + 1) ^ 2 := wordLimit_le hd ht
  have hx : m + 1 < 2 ^ bits := (Nat.log2_lt (Nat.succ_ne_zero m)).mp (Nat.lt_succ_self _)
  have hy := nat_fits_at_log extraWords
  have hs : extraWords * (m + 1) ^ 2 < 2 ^ (extraWords.log2 + 1 + 2 * bits) := by
    rw [pow_add, Nat.mul_comm 2, pow_mul]
    exact Nat.mul_lt_mul_of_le_of_lt hy.le (Nat.pow_lt_pow_left hx (by decide)) (by positivity)
  have ha : prior ≤ W - 1 := by unfold W; omega
  have hb : extraWords.log2 + 1 + 2 * bits ≤ W - 1 := by unfold W; omega
  have hfit : wordLimit l hd < 2 ^ W := by
    have h₁ : floor < 2 ^ (W - 1) := hfloor.trans_le (Nat.pow_le_pow_right (by decide) ha)
    have h₂ := hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have he : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
      calc
        2 ^ W = 2 ^ ((W - 1) + 1) := congrArg (2 ^ ·) (by unfold W; omega)
        _ = _ := by rw [pow_succ, Nat.mul_two]
    rw [he]
    omega
  have hnonzero : wordLimit l hd ≠ 0 := by unfold wordLimit; omega
  have hwLog := (Nat.log2_lt hnonzero).mpr hfit
  have hu : l.unit ≤ (m + 1).log2 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 90112)).trans
    (Lookahead.scaled_unit_le_log 90112 (m + 1))
  have hscore : Scores.wordWidth l.side l.unit ≤ 179200000264 * bits := by
    unfold Scores.wordWidth Scores.exponent bits
    change 128 * (1400000000 * l.unit + 1) + 8 * ((m + 1).log2 + 1) + 128 ≤ _
    omega
  unfold wordWidth
  change max prior (max ((wordLimit l hd).log2 + 1) (Scores.wordWidth l.side l.unit)) ≤ W
  have hsW : 179200000264 * bits ≤ W := by unfold W; omega
  exact max_le (ha.trans (Nat.sub_le ..)) (max_le (by omega) (hscore.trans hsW))

end Rubik.Cube.Slotnet61.Lookahead.Core
