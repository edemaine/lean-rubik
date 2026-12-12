module

public import Rubik.Slotnet61LookaheadCoreCorrect
public import Rubik.Slotnet61LookaheadCoreTime
public import Rubik.Slotnet61EvenRAM
import all Rubik.Slotnet61EvenRAM
import Mathlib.Tactic

/-! Run corrected-color lookahead on the even cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.EvenRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass Filter
open scoped Topology
open Rubik.Cube.Slotnet61.EvenRAM (preprocessBank solveBank decodePrefix solve_inj
  preprocess_inj separate)

attribute [local irreducible] letters OrbitLookup.tableLength

def code : Code .standard 388 :=
  .seq (RawSolverRAM.preprocessCode.rename preprocessBank) (Core.code.rename solveBank)

noncomputable def layout (m n bound : ℕ) : CoreRAM.Layout :=
  Core.allocate m m 0 (RawSolverRAM.outputBase m 1 n bound)

noncomputable def wordWidth (m n bound : ℕ) : ℕ :=
  Core.wordWidth (layout m n bound) le_rfl (RawSolverRAM.wordWidth m 1 n bound)

noncomputable def samples (m n bound : ℕ) (rank : EvenWires ≃ Fin letters) (y : Data 388) :
    Fin m → EvenWires := fun j =>
  let k := y.mem ((SelectorLayout.layout (m := m) (layout m n bound).origin rank).ranks + j.val)
  if h : k < letters then rank.symm ⟨k, h⟩ else 1

set_option maxHeartbeats 1000000 in
theorem exec_from {m n bound w : ℕ} (hm : 2 ≤ m) (hu : 0 < integerWidthUnitFor defaultBits (m + 1))
    (hBase : 0 < integerWidthUnit (m + 1)) {policy : RoutingPolicy}
    (rates : CertifiedRates policy)
    (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound) (rank : EvenWires ≃ Fin letters)
    (hw : wordWidth m n bound ≤ w)
    (scramble : List (Move m)) (x : Data 388)
    (hp : RawSolverRAM.InputRegisters m 1 n bound (x.comap preprocessBank))
    (hr : RawSolverRAM.PreprocessMemory 1 bound e (execute scramble solved) x.mem)
    (hcRegs : (x.comap solveBank).regs = Core.initialRegs (layout m n bound) le_rfl)
    (hg : Core.Geometry (layout m n bound) (RawSolverRAM.outputBase m 1 n bound) policy le_rfl rank x.mem) :
    let l := layout m n bound
    let q := execute scramble solved
    ∃ y suffix, ExecWithin w code x y
        (RawSolverRAM.preprocessingTime m bound + Core.time l le_rfl) ∧
      Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
      let word := decodePrefix m n bound y ++ sampleRows (samples m n bound rank y) ++ suffix
      Solves word q ∧ (word.length : ℝ) ≤ gridBudget m l.unit l.width +
        ((bound : ℝ) + 12688) * (m + 1) + 144 * m * l.width := by
  let l := layout m n bound
  let q := execute scramble solved
  let floor := RawSolverRAM.outputBase m 1 n bound
  have hW : 0 < l.width := by change 0 < (176 * integerWidthUnit (m + 1)) ^ 2; exact pow_pos (Nat.mul_pos (by decide) hBase) _
  have hwidth : RawSolverRAM.wordWidth m 1 n bound ≤ w := (le_max_left _ _).trans hw
  obtain ⟨z, hz, hPrep, hzRegs⟩ := ExecWithin.rename_post preprocess_inj (Q := fun z' =>
    RawSolverRAM.Preprocessed m 1 n bound scramble (x.comap preprocessBank) z')
    (by
      obtain ⟨z', run, h⟩ := RawSolverRAM.exec_preprocess_core e hb scramble (x.comap preprocessBank) hp hr
      exact ⟨z', ExecWithin.mono_width RawSolverRAM.preprocessCode_width_independent run hwidth, h⟩)
  let preWord := RawSolverRAM.packetWord m 1 n bound (z.comap preprocessBank)
  let corrected := scramble ++ preWord
  have hCoreRegs : Core.Registers l floor le_rfl rank (z.comap solveBank) := by
    exact Core.initial_registers_of_regs l floor le_rfl rank _ (funext fun j =>
      (hzRegs _ (fun i => separate i j)).trans (congrFun hcRegs j))
  have hGeometry : Core.Geometry l floor policy le_rfl rank z.mem :=
    Core.geometry_frame (raw := 0) (floor := floor ) le_rfl policy rank hg hPrep.upperMemory
  have hSpace : Core.Space l floor le_rfl w := (Core.allocate_space le_rfl hu hW
    (by simpa only [Nat.zero_add] using RawSolverRAM.colors_below_output m 1 n bound)).mono hw
  let a := Selection.chooseRows policy l.unit corrected (events l.unit l.width (activeDepths l.side l.active))
    (DepthSelection.alphabetList rank)
  obtain ⟨y, hy, ⟨mem, hRank, hMask, hWord, hDest, hLow⟩, hyRegs⟩ := ExecWithin.rename_post solve_inj
    (Core.exec l le_rfl (by change 0 < m; omega) hu policy rank corrected
      (z.comap solveBank) hCoreRegs hSpace hGeometry hPrep.colors)
  let grid : List (Move m) := (Core.jobs l le_rfl).flatMap (GridEmitter.jobWord (GridRAM.parameters l.unit) l.grid mem)
  let repair := RepairRAM.repairWord m l.width (execute corrected solved) rank.symm (rank ∘ a)
  let suffix := grid ++ repair
  have hSamples : samples m n bound rank y = a := by
    funext j
    unfold samples
    rw [show y.mem ((SelectorLayout.layout (m := m) l.origin rank).ranks + j.val) = (rank (a j)).val from hRank j]
    exact (dite_eq_left (rank (a j)).isLt).trans (rank.symm_apply_apply _)
  have hFloor : floor ≤ l.origin :=
    (Nat.le_add_right floor OrbitLookup.tableLength).trans hSpace.chooser.rareBelow
  have hPrefix : decodePrefix m n bound y = preWord := by
    unfold decodePrefix RawSolverRAM.packetWord preWord
    have he : (y.comap preprocessBank).regs = (z.comap preprocessBank).regs := by
      funext i
      exact hyRegs _ (fun j => (separate i j).symm)
    rw [he]
    apply congrArg (localPreprocess _)
    funext j
    apply congrArg (fun k => depthWord j.succ (PreprocessTable.correction bound k))
    apply hLow
    apply LT.lt.trans_le _ hFloor
    have hj := j.isLt
    dsimp [floor, RawSolverRAM.outputBase, RawSolverRAM.replayLayout]
    change (RawSolverRAM.selectLayout m 1 n bound).dest + j.val < _
    omega
  have hMoves := Core.moves l.grid le_rfl hm hu hW corrected rank rates mem hMask
  have hSolve := Core.even_word policy hm hu corrected a rank grid hPrep.exceptional hMoves.1
  have cat (v w : List (Move m)) (s : State m) : execute (v ++ w) s = execute w (execute v s) :=
    (centerGrid m faceIndex).execute_append v w s
  refine ⟨y, suffix, hz.seq hy, hWord, hDest, ?_, ?_⟩
  · rw [hPrefix, hSamples]
    change execute ((preWord ++ sampleRows a) ++ suffix) q = solved
    rw [List.append_assoc, cat, ← cat scramble preWord]
    exact hSolve
  · rw [hPrefix, hSamples]
    simp only [List.length_append, Nat.cast_add]
    have h := hMoves.2
    change ((sampleRows a).length : ℝ) + (suffix.length : ℝ) ≤
      gridBudget m l.unit l.width + 12688 * ((m : ℝ) + 1) + 144 * m * l.width at h
    change (preWord.length : ℝ) + (sampleRows a).length + suffix.length ≤
      gridBudget m l.unit l.width + ((bound : ℝ) + 12688) * (m + 1) + 144 * m * l.width
    have hp : (preWord.length : ℝ) ≤ bound * (m + 1) := by exact_mod_cast hPrep.prefixLength
    linarith

def timeCoeff (bound : ℕ) : ℕ := 29 * ((PreprocessTable.prefixes bound).length + 1) + 497 + Core.timeCoeff

private theorem width_add (w prior constant extra bits : ℕ)
    (hprior : prior ≤ 64 + 2 * bits + constant) (hw : w ≤ prior + extra + 1920265 * bits + 3) :
    w ≤ constant + extra + 1920267 * bits + 67 := by omega

theorem bounds_eventually (n bound : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let l := layout m n bound
      2 ≤ m ∧ 0 < integerWidthUnitFor defaultBits (m + 1) ∧ 0 < integerWidthUnit (m + 1) ∧
        RawSolverRAM.preprocessingTime m bound + Core.time l le_rfl ≤
          timeCoeff bound * (m + 1) ^ 2 ∧
        wordWidth m n bound ≤ (RawSolverRAM.constantWords n bound + 2).log2 + Core.extraWords.log2 +
          1920267 * ((m + 1).log2 + 1) + 67 ∧
        gridBudget m l.unit l.width + ((bound : ℝ) + 12688) * (m + 1) + 144 * m * l.width ≤
          (moveCoefficient + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  let K : ℝ := (bound : ℝ) + 12688
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hx.eventually (realGridBudget_eventually (K + sampleWordBound) (moveCoefficient + ε)
      (by linarith [stage_width_coefficient])),
    hn.eventually integerWidthUnit_admissible, radix_time_eventually,
    ((widthUnitFor_tendsto (b := defaultBits) (by decide)).comp hx).eventually_gt_atTop 0,
    eventually_ge_atTop (2 : ℕ)] with m hbudget hunit hsort hu hm
  let l := layout m n bound
  have hbase := hunit.1
  have hW : 0 < l.width := pow_pos (Nat.mul_pos (by decide) hbase) _
  have hu' : 0 < l.unit := by
    change 0 < widthUnitFor defaultBits ((m : ℝ) + 1) at hu
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by simp] at hu
    change 0 < integerWidthUnitFor defaultBits (m + 1)
    simpa only [widthUnitFor, Nat.floor_natCast] using hu
  have hsort' := hsort (activeDepths l.side l.active)
  have hgrid : Core.gridTime l (le_rfl : m ≤ m) ≤ Core.gridCoeff * (m + 1) ^ 2 :=
    Core.gridTime_le (le_rfl : m ≤ m) hu' hW hsort'
  have htime := Core.time_le l (le_rfl : m ≤ m) hgrid
  change Core.time l (le_rfl : m ≤ m) ≤ Core.timeCoeff * (m + 1) ^ 2 at htime
  have hTime := Nat.add_le_add (Rubik.Cube.Slotnet61.EvenRAM.preprocessingTime_le m bound) htime
  have hlog : 1 ≤ (m + 1).log2 := Nat.le_log2 (Nat.succ_ne_zero m) |>.mpr (by omega)
  have hPrior := RawSolverRAM.wordWidth_le (n := n) (bound := bound) (w := 1) (m := m)
    (by decide) (by omega) hlog
  have hWidth := Core.logarithmic_width (raw := 0) (d := m) (le_rfl : m ≤ m)
    (RawSolverRAM.outputBase_fits m 1 n bound) hgrid
  change wordWidth m n bound ≤ _ at hWidth
  have hWidth' := width_add _ (RawSolverRAM.wordWidth m 1 n bound) _ Core.extraWords.log2
    ((m + 1).log2 + 1) hPrior hWidth
  refine ⟨hm, hu', hbase, (by simpa only [timeCoeff, Nat.add_mul] using hTime), hWidth', ?_⟩
  let x : ℝ := (m : ℝ) + 1
  have hmx : (m : ℝ) ≤ x := by unfold x; linarith
  change realGridBudget (K + sampleWordBound) x ≤ _ at hbudget
  have hB := gridBudget_le_real hmx K
  have hX : x = ((m + 1 : ℕ) : ℝ) := by unfold x; simp
  rw [show widthUnitFor BlockBudget.bits x = l.unit by rw [hX, widthUnitFor, Nat.floor_natCast]; rfl,
    show superWidth x = l.width by unfold superWidth denseWidth; rw [hX, widthUnit_natCast]; rfl] at hB
  exact hB.trans hbudget

end Rubik.Cube.Slotnet61.Lookahead.EvenRAM
