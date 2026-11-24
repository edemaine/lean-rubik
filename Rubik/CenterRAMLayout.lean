module

public import Rubik.CenterSolverRAM
import Mathlib.Tactic

/-! Place the prepared center input and all buffers in a concrete word-RAM layout. -/

@[expose] public section

namespace Rubik.Cube.CenterSolverRAM

open Cslib.WordRAM CenterStageRAM

def headerBase (m : ℕ) : ℕ := 24 * (m * m)

def denseLayout (m w : ℕ) : Params :=
  let masks := headerBase m + 61 * (1 + fieldCount * (m / w + 1))
  ⟨m, w, 0, masks, masks + w * m + 2 * m⟩

def outputBase (m w : ℕ) : ℕ := (denseLayout m w).table + 6 ^ 24

def wordLimit (m w : ℕ) : ℕ :=
  outputBase m w + 61 * perStageCapacity (denseLayout m w) +
    2 ^ w * (m + 1) + stripWordWidth m w + 18 * (m + 1)

def wordWidth (m w : ℕ) : ℕ := (wordLimit m w).log2 + 1

private theorem limit_fits (m w : ℕ) : Fits (wordWidth m w) (wordLimit m w) := by
  apply (Nat.log2_lt ?_).mp (Nat.lt_succ_self _)
  unfold wordLimit
  omega

theorem denseLayout_valid (m w : ℕ) (hw : 0 < w) (hwm : w ≤ m) :
    Valid (wordWidth m w) (denseLayout m w) := by
  have hf := limit_fits m w
  have hkey : 2 ^ w * m ≤ 2 ^ w * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hmask : 2 ^ w ≤ 2 ^ w * (m + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  refine ⟨hw, hwm, ?_, ?_, hf.of_le ?_, hf.of_le ?_, hf.of_le ?_, hf.of_le ?_, hf.of_le ?_⟩
  · change 0 + 24 * (m * m) ≤ _
    simp [denseLayout, headerBase]
  · change (denseLayout m w).masks + (w * m + 2 * m) ≤ (denseLayout m w).table
    simp only [denseLayout, Nat.add_assoc]
    rfl
  · change outputBase m w ≤ wordLimit m w
    unfold wordLimit
    omega
  · change 2 ^ w ≤ wordLimit m w
    unfold wordLimit
    omega
  · change 2 ^ w * m ≤ wordLimit m w
    unfold wordLimit
    omega
  · change stripWordWidth m w ≤ wordLimit m w
    unfold wordLimit
    omega
  · change 18 * (m + 1) ≤ wordLimit m w
    unfold wordLimit
    omega

def denseMemory {m : ℕ} (w : ℕ) (q : State m) (a : ℕ) : ℕ :=
  let p := denseLayout m w
  if a < headerBase m then
    (CenterPlanRAM.orbitColors q (a / 24) ⟨a % 24, Nat.mod_lt _ (by decide)⟩).val
  else if a < p.masks then (headers p 0 (headerBase m) 61)[a - headerBase m]?.getD 0
  else if p.table ≤ a ∧ a < outputBase m w then orbitRoutingTable (a - p.table)
  else 0

/-- Start the fixed program with the prepared cube colors and the dimensions'
strip headers. The fixed routing table occupies a read-only range. -/
def prepare {m : ℕ} (w : ℕ) (q : State m) : Data 82 :=
  ⟨fun r => if r = cursor then headerBase m else if r = one then 1
    else if r = output then outputBase m w else 0, denseMemory w q⟩

private theorem prepared_colors {m : ℕ} (w : ℕ) (q : State m) :
    CenterPlanRAM.InputColors (denseLayout m w).colors q (prepare w q).mem := by
  intro j hj k
  have hk := k.isLt
  have hlt : 24 * j + k.val < headerBase m := by unfold headerBase; omega
  rw [show (denseLayout m w).colors = 0 from rfl, Nat.zero_add]
  change denseMemory w q (24 * j + k.val) = _
  rw [denseMemory, ite_eq_left hlt]
  have hdiv : (24 * j + k.val) / 24 = j := by omega
  have hmod : (24 * j + k.val) % 24 = k.val := by omega
  simp only [hdiv, hmod, Fin.eta]

private theorem prepared_headers {m : ℕ} (w : ℕ) (q : State m) :
    Block.HoldsList (headerBase m) (headers (denseLayout m w) 0 (headerBase m) 61) (prepare w q).mem := by
  intro i
  let p := denseLayout m w
  have he : headerBase m + (headers p 0 (headerBase m) 61).length = p.masks := by
    rw [headers_length]
    rfl
  change denseMemory w q (headerBase m + i.val) = _
  have hi : headerBase m + i.val < p.masks := by
    rw [← he]
    exact Nat.add_lt_add_left i.isLt _
  rw [denseMemory, ite_eq_right (by omega), ite_eq_left hi]
  simp only [Nat.add_sub_cancel_left, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

private theorem prepared_table {m : ℕ} (w : ℕ) (q : State m) (k : ℕ) (hk : k < 6 ^ 24) :
    (prepare w q).mem ((denseLayout m w).table + k) = orbitRoutingTable k := by
  have hm : headerBase m ≤ (denseLayout m w).masks := by simp [denseLayout]
  have ht : (denseLayout m w).masks ≤ (denseLayout m w).table := by
    change (denseLayout m w).masks ≤ (denseLayout m w).masks + w * m + 2 * m
    omega
  change denseMemory w q ((denseLayout m w).table + k) = _
  have hbound : (denseLayout m w).table ≤ (denseLayout m w).table + k ∧
      (denseLayout m w).table + k < outputBase m w :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
  rw [denseMemory, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left hbound, Nat.add_sub_cancel_left]

/-- The fixed program needs only the prepared sticker state and the strip width.
Its output is the verified physical solution in the encoded move format. -/
theorem exec_prepared {m w : ℕ} (hw : 0 < w) (hwm : w ≤ m)
    (hlog₁ : Nat.log 2 (m + 1) + 1 ≤ 4 * w) (hlog₂ : w ≤ Nat.log2 (m + 1))
    (scramble : List (Move m))
    (hprep : ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s →
      execute scramble solved s = solved s) :
    let word := permnet61SortedPlan w (execute scramble solved)
    ∃ y, ExecWithin (wordWidth m w) code (prepare w (execute scramble solved)) y (276819 * m ^ 2) ∧
      Solves word (execute scramble solved) ∧
      Block.HoldsList (outputBase m w) (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      auxiliaryWords (denseLayout m w) ≤ 2930 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 := by
  let x := prepare w (execute scramble solved)
  have h₁ : x.regs one = 1 := rfl
  have hc : x.regs cursor = headerBase m := rfl
  have ho : x.regs output = outputBase m w := rfl
  have hhead : x.regs cursor + 61 * Params.headerSpan (denseLayout m w) ≤ (denseLayout m w).masks :=
    Nat.le_refl _
  have hfit : Fits (wordWidth m w) (x.regs output + 61 * perStageCapacity (denseLayout m w)) := by
    apply (limit_fits m w).of_le
    rw [ho]
    unfold wordLimit
    omega
  obtain ⟨y, he, hsolve, hs, _, ha, _⟩ := exec (denseLayout_valid m w hw hwm) hlog₁ hlog₂ scramble
    x h₁ (by rw [hc]; exact prepared_headers w _) hhead (prepared_colors w _)
    (fun k hk => prepared_table w _ k hk) (by rw [ho]; exact Nat.le_refl _) hfit hprep
  exact ⟨y, he, hsolve, ho ▸ hs, ha⟩


theorem wordWidth_le (m w : ℕ) (hw : 0 < w) (hwm : w ≤ m)
    (hlog : w ≤ Nat.log2 (m + 1)) :
    wordWidth m w ≤ 63 + 2 * (Nat.log2 (m + 1) + 1) := by
  let p := denseLayout m w
  have hwLog : 2 ^ w ≤ m + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hlog).trans ((Nat.le_log2 (Nat.succ_ne_zero m)).mp le_rfl)
  have hcap := Nat.mul_le_mul_left 61 (perStageCapacity_le p hw hwm)
  have hmul := Nat.mul_le_mul_right (m + 1) hwLog
  have hwmul := Nat.mul_le_mul_right m hwm
  have hdiv : m / w ≤ m := Nat.div_le_self _ _
  have hlogM := Nat.log2_le_self (m + 1)
  have hwidth : stripWordWidth m w ≤ 4 * (m + 2) := by
    unfold stripWordWidth Cslib.Algorithms.WordRAM.RadixSort.layoutWidth logWidth
    rw [← Nat.log2_eq_log_two]
    omega
  have hsafe : wordLimit m w ≤ 6 ^ 24 + 20000 * (m + 1) ^ 2 := by
    change 61 * perStageCapacity p ≤ 61 * (240 * m ^ 2) at hcap
    change headerBase m + 61 * (1 + 23 * (m / w + 1)) + w * m + 2 * m + 6 ^ 24 +
      61 * perStageCapacity p + 2 ^ w * (m + 1) + stripWordWidth m w + 18 * (m + 1) ≤ _
    unfold headerBase
    nlinarith only [hcap, hmul, hwmul, hdiv, hwidth]
  have hbig : 6 ^ 24 + 20000 * (m + 1) ^ 2 ≤ 2 ^ 63 * (m + 1) ^ 2 := by
    have h1 : 1 ≤ (m + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    nlinarith only [h1]
  have hpow : (m + 1) ^ 2 < 2 ^ (2 * (Nat.log2 (m + 1) + 1)) := by
    rw [Nat.mul_comm 2, pow_mul]
    have h := (Nat.log2_lt (Nat.succ_ne_zero m)).mp (Nat.lt_succ_self (Nat.log2 (m + 1)))
    simp only [pow_two]
    exact (Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos m)).trans_le (Nat.mul_le_mul_left _ h.le)
  have hall : wordLimit m w < 2 ^ (63 + 2 * (Nat.log2 (m + 1) + 1)) := by
    rw [pow_add]
    exact (hsafe.trans hbig).trans_lt (Nat.mul_lt_mul_of_pos_left hpow (by decide))
  have hpos : wordLimit m w ≠ 0 := by unfold wordLimit; omega
  exact (Nat.log2_lt hpos).mpr hall

end Rubik.Cube.CenterSolverRAM
