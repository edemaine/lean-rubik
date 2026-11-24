module

public import Rubik.RawRAMInput
public import Rubik.RawRAMBounds
import Mathlib.Tactic

/-! The raw-color RAM program attains the paper's move coefficient with
quadratic time in the side length and near-linear auxiliary words. -/

@[expose] public section

namespace Rubik.Cube.RawSolverRAM

open Filter Cslib.WordRAM

set_option maxHeartbeats 700000 in
theorem solve_eventually {n bound : ℕ} (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let w := stripWidth ((m : ℝ) + 1)
      let q := execute scramble solved
      ∃ y, ExecWithin (wordWidth m w n bound) code (prepare w bound e q) y
          ((29 * (PreprocessTable.prefixes bound).length + 277345) * m ^ 2) ∧
        wordWidth m w n bound ≤
          64 + 2 * (Nat.log2 (m + 1) + 1) + (constantWords n bound + 2).log2 ∧
        auxiliaryWords m w n bound ≤
          2932 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 82 + constantWords n bound ∧
        let pre := packetWord m w n bound y
        let rest := permnet61SortedPlan w (execute pre q)
        Solves (pre ++ rest) q ∧
        ((pre ++ rest).length : ℝ) ≤ (61 / 2 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 /
          lg (2 * ((m : ℝ) + 1)) ∧
        Block.HoldsList (outputBase m w n bound) (rest.map ColumnTurnsRAM.encodeMove) y.mem ∧
        (y.comap routeBank).regs CenterStageRAM.output = outputBase m w n bound + rest.length := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (stageBudget_eventually 61 30 48 2 (ε / 2) (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (linear_negligible bound (ε / 2) (by linarith))
  filter_upwards [stripWidth_admissible_eventually, eventually_ge_atTop (max N K)] with m hm hlarge
  intro scramble
  let w := stripWidth ((m : ℝ) + 1)
  obtain ⟨hw, hwm, hlog₁, hlog₂⟩ := hm
  obtain ⟨y, hy, hsol, hpre, hout, hlen⟩ :=
    exec_prepared_input e hw hwm hlog₁ hlog₂ hb scramble
  refine ⟨y, hy.mono (time_le (hw.trans_le hwm)), wordWidth_le hw hwm hlog₂,
    auxiliaryWords_le hw hwm hlog₂, hsol, ?_, hout, hlen⟩
  let pre := packetWord m w n bound y
  let rest := permnet61SortedPlan w (execute pre (execute scramble solved))
  have hpre' : (pre.length : ℝ) ≤ (ε / 2) * (2 * ((m : ℝ) + 1)) ^ 2 /
      lg (2 * ((m : ℝ) + 1)) :=
    (Nat.cast_le.mpr hpre).trans (by simpa using hK (m + 1) (by omega))
  have hrest : (rest.length : ℝ) ≤ (61 / 2 + ε / 2) * (2 * ((m : ℝ) + 1)) ^ 2 /
      lg (2 * ((m : ℝ) + 1)) := by
    have hbnd :=
      (permnet61SortedPlan_length (w := w) (execute pre (execute scramble solved))).trans
        (show 61 * ((m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)) ≤
          61 * (((m + 1) / w + 1) * (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) by
            gcongr <;> omega)
    refine (Nat.cast_le.mpr hbnd).trans ?_
    have h := (hN (m + 1) (by omega)).2
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
    convert h using 1
  rw [List.length_append, Nat.cast_add]
  exact (add_le_add hpre' hrest).trans_eq (by ring)

end Rubik.Cube.RawSolverRAM
