module

public import Rubik.Slotnet61CoreInput
import Mathlib.Tactic

/-! The allocated arrays require logarithmic word width. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

theorem gridTime_le {m d raw floor : ℕ} (hd : d ≤ m) (hu : 0 < integerWidthUnit (m + 1))
    (hSort : gridSortTime (integerWidthUnit (m + 1)) ((176 * integerWidthUnit (m + 1)) ^ 2) (activeDepths m d) ≤
      447801 * (m + 1) ^ 2) : gridTime (allocate m d raw floor hd) hd ≤ 1972801 * (m + 1) ^ 2 := by
  have hW : 0 < (176 * integerWidthUnit (m + 1)) ^ 2 := by positivity
  have h := GridJobs.time_sum_le hd hu hW
  change gridTime (allocate m d raw floor hd) hd ≤
    gridSortTime (integerWidthUnit (m + 1)) ((176 * integerWidthUnit (m + 1)) ^ 2) (activeDepths m d) +
      1525000 * (m + 1) ^ 2 at h
  exact (h.trans (Nat.add_le_add_right hSort _)).trans_eq (by ring)

def extraWords : ℕ := OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
  (letters + 612) + (16 * letters ^ 2) * SelectorInit.registers.length + 1972801 * 100 + 7 +
  DepthPass.layoutWordsConstant +
  8 + 1972801 + 144 + 18 + 246

attribute [local irreducible] extraWords

theorem nat_fits_at_log (n : ℕ) : n < 2 ^ (n.log2 + 1) := by
  by_cases he : n = 0
  · simp [he]
  · exact (Nat.log2_lt he).mp (Nat.lt_succ_self _)

theorem wordLimit_le {m d raw floor : ℕ} (hd : d ≤ m) (hu : 0 < integerWidthUnit (m + 1))
    (ht : gridTime (allocate m d raw floor hd) hd ≤ 1972801 * (m + 1) ^ 2) :
    wordLimit (allocate m d raw floor hd) hd ≤ floor + extraWords * (m + 1) ^ 2 := by
  let l := allocate m d raw floor hd
  let sq := (m + 1) ^ 2
  change wordLimit l hd ≤ floor + extraWords * sq
  have hp : 0 < sq := pow_pos (Nat.succ_pos _) _
  have hm : m ≤ sq := (Nat.le_succ m).trans (by unfold sq; rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hms : m * m ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hmix : (m + 1) * m ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hside : m + 1 ≤ sq := by unfold sq; rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hu' : l.unit ≠ 0 := Nat.ne_of_gt hu
  have hW : l.width ≠ 0 := by
    change (176 * integerWidthUnit (m + 1)) ^ 2 ≠ 0
    positivity
  have hS : selectorRoom m d l.unit l.width * SelectorInit.registers.length ≤
      ((16 * letters ^ 2) * SelectorInit.registers.length) * sq := by
    rw [selectorRoom, ite_eq_right hu', pow_two m]
    calc
      _ = ((16 * letters ^ 2) * SelectorInit.registers.length) * (m * m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hms
  have hG : gridRoom hd l.unit l.width * GridHeaders.registers.length ≤ (1972801 * 100) * sq := by
    rw [gridRoom, ite_eq_right hW]
    calc
      _ ≤ (1972801 * sq) * 100 := Nat.mul_le_mul (by omega) GridHeaders.registers_length
      _ = _ := by ring
  have hR : (m * m) * TablePacketStream.registers.length ≤ 7 * sq := by
    change (m * m) * 7 ≤ _
    rw [Nat.mul_comm _ 7]
    exact Nat.mul_le_mul_left _ hms
  have hScratch : setupScratchWords m ≤ (letters + 612) * sq := by
    unfold setupScratchWords
    simp only [Nat.add_mul]
    have hLetters := Nat.le_mul_of_pos_right letters hp
    omega
  have hO : l.origin ≤ floor + (OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
      (letters + 612) + (16 * letters ^ 2) * SelectorInit.registers.length + 1972801 * 100 + 7) * sq := by
    change floor + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
      setupScratchWords m + selectorRoom m d l.unit l.width * SelectorInit.registers.length +
      gridRoom hd l.unit l.width * GridHeaders.registers.length +
      (m * m) * TablePacketStream.registers.length ≤ _
    have hFixed := Nat.le_mul_of_pos_right (OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords) hp
    simp only [Nat.add_mul] at hFixed hScratch ⊢
    omega
  have hM : l.grid.masks ≤ l.origin + DepthPass.layoutWordsConstant * sq := DepthPass.wordLimit_le l.origin m
  have hOut : l.output ≤ l.grid.masks + 8 * sq := by
    change l.grid.masks + (m + 1) * m + m * m + 2 * m + m ≤ _
    omega
  have ht' : gridTime l hd ≤ 1972801 * sq := ht
  have hconstant := Nat.le_mul_of_pos_right 246 hp
  change l.output + gridTime l hd + 144 * (m * m) + 18 * (m + 1) + 246 ≤ _
  unfold extraWords
  simp only [Nat.add_mul] at hO ⊢
  omega

theorem logarithmic_width {m d raw floor prior : ℕ} (hd : d ≤ m) (hu : 0 < integerWidthUnit (m + 1))
    (hfloor : Fits prior floor) (ht : gridTime (allocate m d raw floor hd) hd ≤ 1972801 * (m + 1) ^ 2) :
    wordWidth (allocate m d raw floor hd) hd prior ≤
      prior + extraWords.log2 + 2948 * ((m + 1).log2 + 1) + 3 := by
  let l := allocate m d raw floor hd
  let bits := (m + 1).log2 + 1
  let W := prior + extraWords.log2 + 2948 * bits + 3
  change wordWidth l hd prior ≤ W
  have hsize : wordLimit l hd ≤ floor + extraWords * (m + 1) ^ 2 := wordLimit_le hd hu ht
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
  have hscore : scoreWordWidth l.side l.unit ≤ 2947 * bits := scoreWidth_le m
  unfold wordWidth
  exact max_le (by unfold W; omega) (max_le (by omega) (by unfold W; omega))

end Rubik.Cube.Slotnet61.CoreRAM
