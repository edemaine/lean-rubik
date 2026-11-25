module

public import Rubik.OddRawRAMInput
public import Rubik.OddRawRAMBounds
public import Rubik.OddApproximation
public import Rubik.RawRAMOutput
import Mathlib.Tactic

/-! The raw odd-cube program realizes the claimed move bound in quadratic time. -/

@[expose] public section

namespace Rubik.Cube.Odd.RawSolverRAM

open Filter Cslib.WordRAM

def readOutput (m w n bound : Nat) (x : Data 137) : Option (List (Move m)) :=
  let base := outputBase m w n bound
  let count := ((x.comap solveBank).comap ReplayAndSolveRAM.centerBank).regs Cube.CenterStageRAM.output - base
  (Cube.RawSolverRAM.decodeBlock m base count x.mem).map fun rest =>
    packetWord m w n bound x ++ rest.map includeMove

theorem readOutput_eq {m w n bound : Nat} {x : Data 137} {rest : List (Cube.Move m)}
    (hwords : Block.HoldsList (outputBase m w n bound) (rest.map Cube.ColumnTurnsRAM.encodeMove) x.mem)
    (hcount : ((x.comap solveBank).comap ReplayAndSolveRAM.centerBank).regs Cube.CenterStageRAM.output =
      outputBase m w n bound + rest.length) :
    readOutput m w n bound x = some (packetWord m w n bound x ++ rest.map includeMove) := by
  simp only [readOutput, hcount, Nat.add_sub_cancel_left, Cube.RawSolverRAM.decodeBlock_eq hwords]
  rfl

private theorem plan_budget_eventually (bound : Nat) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : Nat in atTop, ∀ (q : Cube.State m) (pre : List (Move m)), pre.length ≤ bound * (m + 1) →
      let w := stripWidth ((m : ℝ) + 1)
      let rest := Cube.permnet61SortedPlan w q
      ((pre ++ rest.map includeMove).length : ℝ) ≤ (61 / 2 + ε) * side m ^ 2 / lg (side m) := by
  let c : ℝ := 61 / 2 + ε / 2
  let δ := ε / 2 / c
  have hc : 0 < c := by dsimp [c]; positivity
  have hδ : 0 < δ := div_pos (by positivity) hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp (stageBudget_eventually 61 30 48 2 (ε / 4) (by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Cube.linear_negligible bound (ε / 4) (by positivity))
  obtain ⟨D, hD⟩ := eventually_atTop.mp (Rubik.Flat.Odd.shift_side δ hδ)
  filter_upwards [eventually_ge_atTop (max N (max K D))] with m hm
  intro q pre hpre
  let x : ℝ := (m : ℝ) + 1
  let w := stripWidth x
  let rest := Cube.permnet61SortedPlan w q
  have hpre' : (pre.length : ℝ) ≤ (ε / 4) * (2 * x) ^ 2 / lg (2 * x) :=
    (show (pre.length : ℝ) ≤ bound * x by dsimp [x]; exact_mod_cast hpre).trans
      (by simpa only [Nat.cast_add, Nat.cast_one] using hK (m + 1) (by omega))
  have hrest : (rest.length : ℝ) ≤ (61 / 2 + ε / 4) * (2 * x) ^ 2 / lg (2 * x) := by
    have hm' : 61 * ((m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)) ≤
        61 * (((m + 1) / w + 1) * (2 * (m + 1) + (30 + 48 * w) * 2 ^ w)) := by
      gcongr <;> omega
    refine (Nat.cast_le.mpr ((Cube.permnet61SortedPlan_length (w := w) q).trans hm')).trans ?_
    have h := (hN (m + 1) (by omega)).2
    norm_num only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at h
    convert h using 1
  have hshift : (2 * x) ^ 2 / lg (2 * x) ≤ (1 + δ) * side m ^ 2 / lg (side m) := by
    simpa only [x, side, Cube.side, Nat.cast_add, Nat.cast_one] using hD (m + 1) (by omega)
  have hfactor : c * (1 + δ) = 61 / 2 + ε := by
    change c * (1 + ε / 2 / c) = _
    rw [mul_add, mul_one, mul_comm c, div_mul_cancel₀ _ hc.ne']
    dsimp [c]
    ring
  change ((pre ++ rest.map includeMove).length : ℝ) ≤ _
  rw [List.length_append, List.length_map, Nat.cast_add]
  calc
    _ ≤ (ε / 4) * (2 * x) ^ 2 / lg (2 * x) + (61 / 2 + ε / 4) * (2 * x) ^ 2 / lg (2 * x) :=
      add_le_add hpre' hrest
    _ = c * ((2 * x) ^ 2 / lg (2 * x)) := by dsimp [c]; ring
    _ ≤ c * ((1 + δ) * side m ^ 2 / lg (side m)) := mul_le_mul_of_nonneg_left hshift hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

/-- A single run from the encoded odd coloring produces its physical solution
with the paper's move coefficient, quadratic time, and near-linear auxiliary words. -/
theorem solve_eventually {n bound : Nat} (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : Nat in atTop, ∀ scramble : List (Move m),
      let w := stripWidth ((m : ℝ) + 1)
      let q := execute scramble solved
      ∃ y word, ExecWithin (wordWidth m w n bound) code (prepare w bound e q) y
          ((29 * (PreprocessTable.commonWords bound).length + 277373) * m ^ 2) ∧
        wordWidth m w n bound ≤ 64 + 2 * (Nat.log2 (m + 1) + 1) + (constantWords n bound + 3).log2 ∧
        auxiliaryWords m w n bound ≤ 2933 * (m * (Nat.log2 (m + 1) + 2)) + 6 ^ 24 + 137 + constantWords n bound ∧
        readOutput m w n bound y = some word ∧ execute word q = solved ∧
        (word.length : ℝ) ≤ (61 / 2 + ε) * side m ^ 2 / lg (side m) := by
  filter_upwards [stripWidth_admissible_eventually, plan_budget_eventually bound ε hε] with m hm hbudget
  intro scramble
  obtain ⟨hw, hwm, hlog₁, hlog₂⟩ := hm
  obtain ⟨y, run, solve, hpre, hwords, hcount⟩ := exec_prepared_input e hw hwm hlog₁ hlog₂ hb scramble
  exact ⟨y, _, run.mono (time_le (hw.trans_le hwm)), wordWidth_le hw hwm hlog₂,
    auxiliaryWords_le hw hwm hlog₂, readOutput_eq hwords hcount, solve, hbudget _ _ hpre⟩

open scoped Topology

/-- The program attains the approximation ratio outside a vanishing fraction
of reachable odd-cube colorings. -/
theorem approximation_eventually {n bound : Nat} (e : Sticker 1 ≃ Fin n)
    (hb : exceptionalConstant ≤ bound) (ratio : ℝ)
    (hRatio : (61 / 2 : ℝ) / cubeCountingConstant < ratio) :
    ∃ cutoff : Nat → Nat, Tendsto (fun m => shortFraction m (cutoff m)) atTop (𝓝 0) ∧
      ∀ᶠ m : Nat in atTop, ∀ q : ReachableState m, ¬ Within (cutoff m) q.val →
        let w := stripWidth ((m : ℝ) + 1)
        ∃ y word, ExecWithin (wordWidth m w n bound) code (prepare w bound e q.val) y
            ((29 * (PreprocessTable.commonWords bound).length + 277373) * m ^ 2) ∧
          readOutput m w n bound y = some word ∧ execute word q.val = solved ∧
          ∀ other : List (Move m), execute other q.val = solved →
            (word.length : ℝ) ≤ ratio * other.length := by
  obtain ⟨ε, hε, hratio, hc, hcompare⟩ := Cube.approximation_slack_of_ratio ratio hRatio
  let cutoff (m : Nat) := ⌊(cubeCountingConstant - ε) * side m ^ 2 / lg (side m)⌋₊
  have hlog (m : Nat) : 0 < lg (side m) := by
    apply Real.logb_pos (by norm_num)
    unfold side Cube.side
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfloor (m : Nat) : (cutoff m : ℝ) ≤ (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) :=
    Nat.floor_le (div_nonneg (mul_nonneg hc (sq_nonneg _)) (hlog m).le)
  refine ⟨cutoff, lower_bound_almost_all ε hε cutoff (Eventually.of_forall hfloor), ?_⟩
  filter_upwards [solve_eventually e hb ε hε] with m hm
  intro q hq
  obtain ⟨scramble, heq⟩ := q.property
  obtain ⟨y, word, run, _, _, output, solve, hlen⟩ := hm scramble
  refine ⟨y, word, heq ▸ run, output, heq ▸ solve, ?_⟩
  intro other hother
  have hlower : (cubeCountingConstant - ε) * side m ^ 2 / lg (side m) < (other.length : ℝ) := by
    by_contra! hle
    exact hq ⟨undo inverse other, by rw [undo_length]; exact Nat.le_floor hle, scramble_of_solution hother⟩
  calc
    (word.length : ℝ) ≤ (61 / 2 + ε) * side m ^ 2 / lg (side m) := hlen
    _ ≤ (ratio * (cubeCountingConstant - ε)) * side m ^ 2 / lg (side m) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcompare (sq_nonneg _)) (hlog m).le
    _ ≤ ratio * other.length := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hlower.le hratio.le

end Rubik.Cube.Odd.RawSolverRAM
