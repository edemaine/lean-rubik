module

public import Rubik.Slotnet61GeometryImage
public import Rubik.Slotnet61CoreWidth
public import Rubik.RawRAMInput
public import Rubik.RawRAMBounds
import Mathlib.Tactic

/-! Run exceptional preprocessing, deterministic sample selection, and the
center solver on the raw colors of an even cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.EvenRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass CoreRAM Filter

attribute [local irreducible] letters CoreRAM.extraWords CoreRAM.timeCoeff

def preprocessBank (i : Fin 123) : Fin 388 := Fin.castAdd 265 i
def solveBank (i : Fin 265) : Fin 388 := Fin.natAdd 123 i

def code : Code .standard 388 :=
  .seq (RawSolverRAM.preprocessCode.rename preprocessBank) (CoreRAM.code.rename solveBank)

noncomputable def layout (m n bound : ℕ) : CoreRAM.Layout :=
  allocate m m 0 (RawSolverRAM.outputBase m 1 n bound) le_rfl

noncomputable def wordWidth (m n bound : ℕ) : ℕ :=
  CoreRAM.wordWidth (layout m n bound) le_rfl (RawSolverRAM.wordWidth m 1 n bound)

def preprocessMemory {m n : ℕ} (bound : ℕ) (pre : Data 123) (a : ℕ) : ℕ :=
  if a < CenterSolverRAM.headerBase m ∨ (RawSolverRAM.selectLayout m 1 n bound).keys ≤ a then pre.mem a else 0

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Sticker 1 ≃ Fin n)
    (rank : EvenWires ≃ Fin letters) (q : State m) : Data 388 :=
  let p := RawSolverRAM.prepare 1 bound e q
  let l := layout m n bound
  ⟨Fin.append p.regs (CoreRAM.initialRegs l le_rfl),
    CoreRAM.initialMemory (raw := 0) (floor := RawSolverRAM.outputBase m 1 n bound)
      (le_rfl : m ≤ m) rank (preprocessMemory (m := m) (n := n) bound p)⟩

private theorem preprocess_inj : Function.Injective preprocessBank := Fin.castAdd_injective 123 265

private theorem solve_inj : Function.Injective solveBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem separate (i : Fin 123) (j : Fin 265) : preprocessBank i ≠ solveBank j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = 123 + j.val at h
  have := i.isLt
  omega

def decodePrefix (m n bound : ℕ) (y : Data 388) : List (Move m) :=
  RawSolverRAM.packetWord m 1 n bound (y.comap preprocessBank)

noncomputable def samples (m n bound : ℕ) (rank : EvenWires ≃ Fin letters) (y : Data 388) :
    Fin m → EvenWires := fun j =>
  let k := y.mem ((DepthPass.layout (m := m) (layout m n bound).origin rank).ranks + j.val)
  if h : k < letters then rank.symm ⟨k, h⟩ else 1

private theorem length_cases (rank : EvenWires ≃ Fin letters) :
    (List.ofFn rank.symm).length = letters := List.length_ofFn

set_option maxHeartbeats 1000000 in
theorem exec_from {m n bound w : ℕ} (hm : 2 ≤ m) (hu : 0 < integerWidthUnit (m + 1))
    (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound) (rank : EvenWires ≃ Fin letters)
    (hw : wordWidth m n bound ≤ w)
    (scramble : List (Move m)) (x : Data 388)
    (hp : RawSolverRAM.InputRegisters m 1 n bound (x.comap preprocessBank))
    (hr : RawSolverRAM.PreprocessMemory 1 bound e (execute scramble solved) x.mem)
    (hcRegs : (x.comap solveBank).regs = CoreRAM.initialRegs (layout m n bound) le_rfl)
    (hg : CoreRAM.Geometry (layout m n bound) le_rfl rank x.mem) :
    let l := layout m n bound
    let q := execute scramble solved
    ∃ y suffix, ExecWithin w code x y
        (RawSolverRAM.preprocessingTime m bound + CoreRAM.time l le_rfl) ∧
      Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
      let word := decodePrefix m n bound y ++ sampleRows (samples m n bound rank y) ++ suffix
      Solves word q ∧ (word.length : ℝ) ≤ gridBudget m l.unit l.width +
        ((bound : ℝ) + 12688) * (m + 1) + 144 * m * l.width := by
  let l := layout m n bound
  let q := execute scramble solved
  let floor := RawSolverRAM.outputBase m 1 n bound
  let alphabet := List.ofFn rank.symm
  have hW : 0 < l.width := by change 0 < (176 * integerWidthUnit (m + 1)) ^ 2; positivity
  have hwidth : RawSolverRAM.wordWidth m 1 n bound ≤ w := (le_max_left _ _).trans hw
  obtain ⟨z, hz, hPrep, hzRegs⟩ := ExecWithin.rename_post preprocess_inj (Q := fun z' =>
    RawSolverRAM.Preprocessed m 1 n bound scramble (x.comap preprocessBank) z')
    (by
      obtain ⟨z', run, h⟩ := RawSolverRAM.exec_preprocess_core e hb scramble (x.comap preprocessBank) hp hr
      exact ⟨z', ExecWithin.mono_width RawSolverRAM.preprocessCode_width_independent run hwidth, h⟩)
  let preWord := RawSolverRAM.packetWord m 1 n bound (z.comap preprocessBank)
  let corrected := scramble ++ preWord
  have hCoreRegs : CoreRAM.Registers l le_rfl rank (z.comap solveBank) := by
    exact initial_registers_of_regs l le_rfl rank _ (funext fun j =>
      (hzRegs _ (fun i => separate i j)).trans (congrFun hcRegs j))
  have hGeometry : CoreRAM.Geometry l le_rfl rank z.mem :=
    geometry_frame (raw := 0) (floor := floor) le_rfl rank hg hPrep.upperMemory
  have hSpace : CoreRAM.Space l le_rfl w := (allocate_space le_rfl
    (by simpa only [Nat.zero_add] using RawSolverRAM.colors_below_output m 1 n bound)).mono hw
  have hGet (i : Fin alphabet.length) : alphabet.get i = rank.symm (i.cast (length_cases rank)) := by
    change (List.ofFn rank.symm)[i.val] = _
    rw [List.getElem_ofFn]
    rfl
  have hAll (a : EvenWires) : a ∈ alphabet := List.mem_ofFn.mpr ⟨rank a, rank.symm_apply_apply _⟩
  let a := assignment l.unit corrected (blocks l) alphabet
  obtain ⟨y, hy, ⟨mem, hRank, hMask, hWord, hDest, hLow⟩, hyRegs⟩ := ExecWithin.rename_post solve_inj
    (CoreRAM.exec l le_rfl (by change 0 < m; omega) hu
      rank alphabet (length_cases rank) (List.nodup_ofFn_ofInjective rank.symm.injective) hGet corrected
      (z.comap solveBank) hCoreRegs hSpace hGeometry hPrep.colors)
  let grid : List (Move m) := (jobs l le_rfl).flatMap (GridEmitter.wordFor l.grid mem)
  let repair := RepairRAM.repairWord m l.width (execute corrected solved) rank.symm (rank ∘ a)
  let suffix := grid ++ repair
  have hSamples : samples m n bound rank y = a := by
    funext j
    unfold samples
    rw [show y.mem ((DepthPass.layout (m := m) l.origin rank).ranks + j.val) = (rank (a j)).val from hRank j]
    exact (dite_eq_left (rank (a j)).isLt).trans (rank.symm_apply_apply _)
  have hFloor : floor ≤ l.origin :=
    (Nat.le_add_right floor OrbitLookup.tableLength).trans hSpace.chooser.tableBelow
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
  have hMoves := CoreRAM.moves l.grid le_rfl hm hu hW corrected rank alphabet hAll mem hMask
  have hSolve := CoreRAM.even_word hm hu corrected a rank grid hPrep.exceptional hMoves.1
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

theorem exec {m n bound : ℕ} (hm : 2 ≤ m) (hu : 0 < integerWidthUnit (m + 1))
    (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound) (rank : EvenWires ≃ Fin letters)
    (scramble : List (Move m)) :
    let l := layout m n bound
    let q := execute scramble solved
    ∃ y suffix, ExecWithin (wordWidth m n bound) code (prepare bound e rank q) y
        (RawSolverRAM.preprocessingTime m bound + CoreRAM.time l le_rfl) ∧
      Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
      let word := decodePrefix m n bound y ++ sampleRows (samples m n bound rank y) ++ suffix
      Solves word q ∧ (word.length : ℝ) ≤ gridBudget m l.unit l.width +
        ((bound : ℝ) + 12688) * (m + 1) + 144 * m * l.width := by
  intro l q
  let x := prepare bound e rank q
  let pre := RawSolverRAM.prepare 1 bound e q
  let input := preprocessMemory (m := m) (n := n) bound pre
  have hp : RawSolverRAM.InputRegisters m 1 n bound (x.comap preprocessBank) :=
    (RawSolverRAM.prepared_registers e q).frame_registers
      (append_registers_left pre.regs (CoreRAM.initialRegs l le_rfl) x.mem)
  have hr : RawSolverRAM.PreprocessMemory 1 bound e q x.mem :=
    (RawSolverRAM.prepared_memory e q).preprocess.frame (fun a ha hf =>
      (initialMemory_input (raw := 0) (le_rfl : m ≤ m) rank input hf).trans (ite_eq_left ha))
  exact exec_from hm hu e hb rank le_rfl scramble x hp hr
    (append_registers_right pre.regs (CoreRAM.initialRegs l le_rfl) x.mem)
    (initial_geometry (raw := 0) (floor := RawSolverRAM.outputBase m 1 n bound) le_rfl hu rank input)

def timeCoeff (bound : ℕ) : ℕ := 29 * ((PreprocessTable.prefixes bound).length + 1) + 497 + CoreRAM.timeCoeff

theorem preprocessingTime_le (m bound : ℕ) :
    RawSolverRAM.preprocessingTime m bound ≤
      (29 * ((PreprocessTable.prefixes bound).length + 1) + 497) * (m + 1) ^ 2 := by
  let p := (PreprocessTable.prefixes bound).length
  have hsq : m * m ≤ (m + 1) ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hpos : m + 1 ≤ (m + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h : 12 * m + 17 ≤ 29 * (m + 1) ^ 2 := by omega
  calc
    _ = p * (12 * m + 17) + (12 * m + 17) + 497 * (m * m) := by unfold RawSolverRAM.preprocessingTime p; ring
    _ ≤ p * (29 * (m + 1) ^ 2) + 29 * (m + 1) ^ 2 + 497 * (m + 1) ^ 2 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left p h) h) (Nat.mul_le_mul_left _ hsq)
    _ = _ := by unfold p; ring

private theorem width_add (w prior constant extra bits : ℕ)
    (hprior : prior ≤ 64 + 2 * bits + constant) (hw : w ≤ prior + extra + 3728 * bits + 3) :
    w ≤ constant + extra + 3730 * bits + 67 := by omega

theorem bounds_eventually (n bound : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let l := layout m n bound
      2 ≤ m ∧ 0 < integerWidthUnit (m + 1) ∧
        RawSolverRAM.preprocessingTime m bound + CoreRAM.time l le_rfl ≤
          timeCoeff bound * (m + 1) ^ 2 ∧
        wordWidth m n bound ≤ (RawSolverRAM.constantWords n bound + 2).log2 + CoreRAM.extraWords.log2 +
          3730 * ((m + 1).log2 + 1) + 67 ∧
        gridBudget m l.unit l.width + ((bound : ℝ) + 12688) * (m + 1) + 144 * m * l.width ≤
          (13928 / 1000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  let K : ℝ := (bound : ℝ) + 12688
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  filter_upwards [hx.eventually (realGridBudget_eventually (K + sampleWordBound) ε hε),
    hn.eventually integerWidthUnit_admissible, gridSortTime_eventually, eventually_ge_atTop (2 : ℕ)] with m hbudget hunit hsort hm
  let l := layout m n bound
  have hu := hunit.1
  have hW : 0 < l.width := by change 0 < (176 * integerWidthUnit (m + 1)) ^ 2; positivity
  have hsort' : gridSortTime l.unit l.width (activeDepths m m) ≤ 447801 * (m + 1) ^ 2 :=
    hsort (activeDepths m m)
  have htime := CoreRAM.time_le l le_rfl hu hW hsort'
  change CoreRAM.time l le_rfl ≤ CoreRAM.timeCoeff * (m + 1) ^ 2 at htime
  have hTime := Nat.add_le_add (preprocessingTime_le m bound) htime
  have hlog : 1 ≤ (m + 1).log2 := Nat.le_log2 (Nat.succ_ne_zero m) |>.mpr (by omega)
  have hPrior := RawSolverRAM.wordWidth_le (n := n) (bound := bound) (w := 1) (m := m)
    (by decide) (by omega) hlog
  have hWidth := CoreRAM.logarithmic_width (raw := 0) (d := m) (le_rfl : m ≤ m) hu
    (RawSolverRAM.outputBase_fits m 1 n bound)
    (CoreRAM.gridTime_le (raw := 0) (floor := RawSolverRAM.outputBase m 1 n bound) le_rfl hu hsort')
  change wordWidth m n bound ≤ _ at hWidth
  have hWidth' := width_add _ (RawSolverRAM.wordWidth m 1 n bound) _ CoreRAM.extraWords.log2
    ((m + 1).log2 + 1) hPrior hWidth
  refine ⟨hm, hu, (by simpa only [timeCoeff, Nat.add_mul] using hTime), hWidth', ?_⟩
  let x : ℝ := (m : ℝ) + 1
  have hmx : (m : ℝ) ≤ x := by unfold x; linarith
  change realGridBudget (K + sampleWordBound) x ≤ _ at hbudget
  have hB := gridBudget_le_real hmx K
  have hX : x = ((m + 1 : ℕ) : ℝ) := by unfold x; simp
  rw [show widthUnit x = l.unit by rw [hX, widthUnit_natCast]; rfl,
    show superWidth x = l.width by unfold superWidth denseWidth; rw [hX, widthUnit_natCast]; rfl] at hB
  exact hB.trans hbudget

/-- From raw even-cube colors, the emitted suffix and the retained prefix
and row packets solve the cube within the improved move budget. -/
theorem solve_eventually {n bound : ℕ} (e : Sticker 1 ≃ Fin n) (hb : exceptionalConstant ≤ bound)
    (rank : EvenWires ≃ Fin letters) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      let l := layout m n bound
      let q := execute scramble solved
      ∃ y suffix, ExecWithin (wordWidth m n bound) code (prepare bound e rank q) y (timeCoeff bound * (m + 1) ^ 2) ∧
        wordWidth m n bound ≤ (RawSolverRAM.constantWords n bound + 2).log2 + CoreRAM.extraWords.log2 +
          3730 * ((m + 1).log2 + 1) + 67 ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := decodePrefix m n bound y ++ sampleRows (samples m n bound rank y) ++ suffix
        Solves word q ∧ (word.length : ℝ) ≤
          (13928 / 1000 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  filter_upwards [bounds_eventually n bound ε hε] with m h
  intro scramble
  obtain ⟨hm, hu, htime, hw, hmoves⟩ := h
  obtain ⟨y, suffix, run, hword, hdest, hsolve, hlength⟩ := exec hm hu e hb rank scramble
  exact ⟨y, suffix, run.mono htime, hw, hword, hdest, hsolve, hlength.trans hmoves⟩

end Rubik.Cube.Slotnet61.EvenRAM
