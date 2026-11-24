module

public import Rubik.RawSolverRAM
import Mathlib.Tactic

/-! Bounds on the auxiliary allocation and word width for the raw-color solver. -/

@[expose] public section

namespace Rubik.Cube.RawSolverRAM

open Cslib.WordRAM

/-- Auxiliary storage covers both fixed tables, the per-depth keys and corrections,
the shared replay block, the sorting workspace, and all registers. -/
def auxiliaryWords (m w n bound : ℕ) : ℕ :=
  CenterSolverRAM.auxiliaryWords (CenterSolverRAM.denseLayout m w) +
    2 * m + constantWords n bound

theorem auxiliaryWords_le {m w n bound : ℕ} (hw : 0 < w) (hwm : w ≤ m)
    (hlog : w ≤ Nat.log2 (m + 1)) :
    auxiliaryWords m w n bound ≤ 2932 * (m * (Nat.log2 (m + 1) + 2)) +
      6 ^ 24 + 82 + constantWords n bound := by
  have h := CenterSolverRAM.auxiliaryWords_le (CenterSolverRAM.denseLayout m w) hw hwm hlog
  change CenterSolverRAM.auxiliaryWords (CenterSolverRAM.denseLayout m w) ≤
    2930 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 at h
  have hm : m ≤ m * (Nat.log2 (m + 1) + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  unfold auxiliaryWords
  omega

theorem wordWidth_le {m w n bound : ℕ} (hw : 0 < w) (hwm : w ≤ m)
    (hlog : w ≤ Nat.log2 (m + 1)) :
    wordWidth m w n bound ≤
      64 + 2 * (Nat.log2 (m + 1) + 1) + (constantWords n bound + 2).log2 := by
  let L := CenterSolverRAM.wordLimit m w
  let C := constantWords n bound + 2
  have hm : 2 * m ≤ L := by unfold L CenterSolverRAM.wordLimit; omega
  have hL : 0 < L := by unfold L CenterSolverRAM.wordLimit; omega
  have hC : 0 < C := by dsimp [C]; omega
  have hsize : wordLimit m w n bound ≤ L * C := calc
    _ = L + 2 * m + constantWords n bound := rfl
    _ ≤ L + L + L * constantWords n bound :=
      Nat.add_le_add (Nat.add_le_add_left hm _) (Nat.le_mul_of_pos_left _ hL)
    _ = L * C := by dsimp [C]; ring
  have hwide : L < 2 ^ CenterSolverRAM.wordWidth m w :=
    (Nat.log2_lt hL.ne').mp (Nat.lt_succ_self _)
  have hconst : C ≤ 2 ^ (C.log2 + 1) :=
    ((Nat.log2_lt hC.ne').mp (Nat.lt_succ_self _)).le
  have hprod : wordLimit m w n bound < 2 ^ (CenterSolverRAM.wordWidth m w + (C.log2 + 1)) := by
    rw [pow_add]
    exact hsize.trans_lt ((Nat.mul_lt_mul_of_pos_right hwide hC).trans_le
      (Nat.mul_le_mul_left _ hconst))
  have hpos : wordLimit m w n bound ≠ 0 := by unfold wordLimit; omega
  have hlog' := (Nat.log2_lt hpos).mpr hprod
  have h := CenterSolverRAM.wordWidth_le m w hw hwm hlog
  unfold wordWidth
  dsimp only [C] at hlog'
  omega

end Rubik.Cube.RawSolverRAM
