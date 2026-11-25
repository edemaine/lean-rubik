module

public import Rubik.OddRawSolverRAM
import Mathlib.Tactic

/-! Resource bounds for the odd program, excluding the input colors and output stream. -/

@[expose] public section

namespace Rubik.Cube.Odd.RawSolverRAM

open Cube.CenterSolverRAM (denseLayout perStageCapacity)

theorem fixed_preprocessing_bound {n : Nat} (e : Sticker 1 ≃ Fin n) :
    exceptionalConstant = n.factorial ^ 2 := by
  let := localFintype
  calc
    _ = Fintype.card (Equiv.Perm (Fin n)) ^ 2 :=
      congrArg (fun k : Nat => k ^ 2) (Fintype.card_congr e.permCongr)
    _ = _ := by rw [Fintype.card_perm, Fintype.card_fin]

def constantWords (n bound : Nat) : Nat :=
  let common := (PreprocessTable.commonWords bound).length
  let radix := (Cube.referenceWords bound).length + 1
  let replayCount := (Cube.PreprocessTable.prefixes bound).length
  common * 6 ^ n + (PacketSelectRAM.localCount bound + common) +
    48 * (replayCount * radix * radix) + 26

theorem outputBase_eq (m w n bound : Nat) :
    outputBase m w n bound = Cube.CenterSolverRAM.outputBase m w + 3 * m + constantWords n bound := by
  unfold outputBase replayLayout translateLayout selectLayout constantWords
  dsimp
  omega

def auxiliaryWords (m w n bound : Nat) : Nat :=
  Cube.CenterSolverRAM.auxiliaryWords (denseLayout m w) + 3 * m + constantWords n bound + 55

theorem auxiliaryWords_le {m w n bound : Nat} (hw : 0 < w) (hwm : w ≤ m)
    (hlog : w ≤ Nat.log2 (m + 1)) :
    auxiliaryWords m w n bound ≤ 2933 * (m * (Nat.log2 (m + 1) + 2)) +
      6 ^ 24 + 137 + constantWords n bound := by
  have h := Cube.CenterSolverRAM.auxiliaryWords_le (denseLayout m w) hw hwm hlog
  change Cube.CenterSolverRAM.auxiliaryWords (denseLayout m w) ≤
    2930 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 at h
  have hm : m ≤ m * (Nat.log2 (m + 1) + 2) := Nat.le_mul_of_pos_right _ (by omega)
  unfold auxiliaryWords
  omega

theorem time_le {m bound : Nat} (hm : 0 < m) :
    time m bound ≤ (29 * (PreprocessTable.commonWords bound).length + 277373) * m ^ 2 := by
  let c := (PreprocessTable.commonWords bound).length
  have h₁ : m ≤ m ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm
  have h₂ : 1 ≤ m ^ 2 := hm.trans_le h₁
  have h₃ : 12 * m + 17 ≤ 29 * m ^ 2 := by omega
  have h₄ : c * (12 * m + 17) ≤ c * (29 * m ^ 2) := Nat.mul_le_mul_left c h₃
  have h₅ : 24 * m + 33 ≤ 57 * m ^ 2 := by omega
  change c * (12 * m + 17) + 24 * m + 30 + (1 + (497 * (m * m) + 2 + 276819 * m ^ 2)) ≤ _
  rw [show (29 * (PreprocessTable.commonWords bound).length + 277373) * m ^ 2 =
      c * (29 * m ^ 2) + 277373 * m ^ 2 by dsimp only [c]; ring]
  rw [← pow_two]
  omega

theorem wordWidth_le {m w n bound : Nat} (hw : 0 < w) (hwm : w ≤ m)
    (hlog : w ≤ Nat.log2 (m + 1)) :
    wordWidth m w n bound ≤
      64 + 2 * (Nat.log2 (m + 1) + 1) + (constantWords n bound + 3).log2 := by
  let L := Cube.CenterSolverRAM.wordLimit m w
  let C := constantWords n bound + 3
  have hL : 0 < L := by unfold L Cube.CenterSolverRAM.wordLimit; omega
  have hC : 0 < C := by dsimp [C]; omega
  have hSmall : 3 * m + 1 ≤ L := by unfold L Cube.CenterSolverRAM.wordLimit; omega
  have hOut : Cube.CenterSolverRAM.outputBase m w + 61 * perStageCapacity (denseLayout m w) ≤ L := by
    unfold L Cube.CenterSolverRAM.wordLimit
    omega
  have hSize : wordLimit m w n bound ≤ L * C := calc
    _ = L + (Cube.CenterSolverRAM.outputBase m w + 61 * perStageCapacity (denseLayout m w)) +
        (3 * m + 1) + constantWords n bound := by
      rw [wordLimit, outputBase_eq]
      dsimp only [L]
      ac_rfl
    _ ≤ L + L + L + L * constantWords n bound :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hOut L) hSmall) (Nat.le_mul_of_pos_left _ hL)
    _ = L * C := by dsimp [C]; ring
  have hWide : L < 2 ^ Cube.CenterSolverRAM.wordWidth m w :=
    (Nat.log2_lt hL.ne').mp (Nat.lt_succ_self _)
  have hConst : C ≤ 2 ^ (C.log2 + 1) :=
    ((Nat.log2_lt hC.ne').mp (Nat.lt_succ_self _)).le
  have hProd : wordLimit m w n bound < 2 ^ (Cube.CenterSolverRAM.wordWidth m w + (C.log2 + 1)) := by
    rw [pow_add]
    exact hSize.trans_lt ((Nat.mul_lt_mul_of_pos_right hWide hC).trans_le (Nat.mul_le_mul_left _ hConst))
  have hPos : wordLimit m w n bound ≠ 0 := by unfold wordLimit; omega
  have hlog' := (Nat.log2_lt hPos).mpr hProd
  have h := Cube.CenterSolverRAM.wordWidth_le m w hw hwm hlog
  unfold wordWidth
  dsimp only [C] at hlog'
  omega

end Rubik.Cube.Odd.RawSolverRAM
