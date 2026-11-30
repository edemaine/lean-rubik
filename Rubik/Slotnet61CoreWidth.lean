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

private theorem jobCount_le (l : Layout) (hd : l.active ≤ l.side) :
    (jobs l hd).length ≤ gridTime l hd := by
  unfold gridTime GridEmitter.remainingTime
  simp only [List.drop_zero]
  induction jobs l hd with
  | nil => simp
  | cons j js ih =>
    have hj : 1 ≤ GridJobs.time l.unit j := by unfold GridJobs.time; split <;> omega
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

def extraWords : ℕ := OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
  (6 * letters ^ 2) * SelectorInit.registers.length + 1972801 * 100 + 7 + DepthPass.layoutWordsConstant +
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
  have hsel := SelectorInit.indices_length_le (W := l.width) hu (activeDepths m d)
  change (SelectorInit.indices (blocks l)).length ≤ 6 * letters ^ 2 * m ^ 2 at hsel
  have hS : (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length ≤
      ((6 * letters ^ 2) * SelectorInit.registers.length) * sq := by
    rw [Nat.mul_right_comm]
    apply Nat.mul_le_mul_right
    exact hsel.trans (Nat.mul_le_mul_left _ (by rwa [pow_two]))
  have hG : (jobs l hd).length * GridHeaders.registers.length ≤ (1972801 * 100) * sq := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul ((jobCount_le l hd).trans ht) GridHeaders.registers_length
  have hR : (RepairRAM.items m d l.width 0).length * TablePacketStream.registers.length ≤ 7 * sq := by
    change (RepairRAM.items m d l.width 0).length * 7 ≤ _
    rw [Nat.mul_comm _ 7]
    exact Nat.mul_le_mul_left _ ((RepairRAM.items_length_le m d l.width 0).trans hms)
  have hO : l.origin ≤ floor + (OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
      (6 * letters ^ 2) * SelectorInit.registers.length + 1972801 * 100 + 7) * sq := by
    change floor + OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords +
      (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length +
      (jobs l hd).length * GridHeaders.registers.length +
      (RepairRAM.items m d l.width 0).length * TablePacketStream.registers.length ≤ _
    have hFixed := Nat.le_mul_of_pos_right (OrbitLookup.tableLength + OrbitLookup.tableLength + RepairRAM.templateWords) hp
    simp only [Nat.add_mul] at hFixed ⊢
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
