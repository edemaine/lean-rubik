module

public import Rubik.Slotnet61LookaheadCoreCorrect
public import Rubik.Slotnet61LookaheadCoreTime
public import Rubik.Slotnet61OddRAM
import all Rubik.Slotnet61OddRAM
import Mathlib.Tactic

/-! Run corrected-color lookahead on the padded odd cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.OddRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass Network Filter
open scoped Topology
open Rubik.Cube.Slotnet61.OddRAM (preprocessBank solveBank decodePrefix solve_inj
  paddingBank floor defaultBase paddingDesc paddedBase paddingWidth paddingRegisters paddingMemory prep_inj pad_inj prep_before_pad prep_before_solve pad_before_solve padding_mem_default padding_mem_addresses)

attribute [local irreducible] letters OrbitLookup.tableLength

open Rubik.Cube.Odd (expandMove collapseMove)

def code : Code .standard 410 := .seq (Odd.RawSolverRAM.preprocessCode.rename preprocessBank)
  (.seq (IndexedCopyRAM.code.rename paddingBank) (Core.code.rename solveBank))

noncomputable def layout (m n bound : ℕ) : CoreRAM.Layout :=
  Core.allocate (m + 1) m (paddedBase m n bound) (floor m n bound)

noncomputable def wordWidth (m n bound : ℕ) : ℕ :=
  Core.wordWidth (layout m n bound) (Nat.le_succ _) (paddingWidth m n bound)

noncomputable def samples (m n bound : ℕ) (rank : EvenWires ≃ Fin letters) (y : Data 410) :
    Fin (m + 1) → EvenWires := fun j =>
  let k := y.mem ((SelectorLayout.layout (m := m + 1) (layout m n bound).origin rank).ranks + j.val)
  if h : k < letters then rank.symm ⟨k, h⟩ else 1

set_option maxHeartbeats 1000000 in
theorem exec_from {m n bound w : ℕ} (hm : 0 < m) (hu : 0 < integerWidthUnitFor defaultBits (m + 2))
    (hBase : 0 < integerWidthUnit (m + 2)) {policy : RoutingPolicy}
    (rates : CertifiedRates policy)
    (e : Odd.Sticker 1 ≃ Fin n) (hb : Odd.exceptionalConstant ≤ bound) (rank : EvenWires ≃ Fin letters)
    (hw : wordWidth m n bound ≤ w)
    (scramble : List (Odd.Move m)) (x : Data 410)
    (hpRegs : (x.comap preprocessBank).regs = (Odd.RawSolverRAM.prepare 1 bound e
      (Odd.execute scramble Odd.solved)).regs)
    (hpadRegs : (x.comap paddingBank).regs = paddingRegisters m n bound)
    (hCore : (x.comap solveBank).regs = Core.initialRegs (layout m n bound) (Nat.le_succ m))
    (hOld : ∀ a < floor m n bound,
      (a < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ a) →
      x.mem a = paddingMemory m n bound
      (Odd.RawSolverRAM.prepare 1 bound e (Odd.execute scramble Odd.solved)).mem a)
    (hg : Core.Geometry (layout m n bound) (floor m n bound) policy (Nat.le_succ m) rank x.mem) :
    let l := layout m n bound
    let q := Odd.execute scramble Odd.solved
    ∃ (y : Data 410) (suffix : List (Move (m + 1))), ExecWithin w code x y
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) +
          Core.time l (Nat.le_succ m)) ∧
      Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
      let word := decodePrefix m n bound y ++ sampleOddRows (samples m n bound rank y) ++ suffix.map collapseMove
      Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ gridBudget (m + 1) l.unit l.width +
        ((bound : ℝ) + 12688 + oddSampleWordBound) * (m + 2) + 144 * (m + 1) * l.width := by
  let l := layout m n bound
  let hd : m ≤ m + 1 := Nat.le_succ m
  let q := Odd.execute scramble Odd.solved
  let old := Odd.RawSolverRAM.prepare 1 bound e q
  let pad := defaultBase m n bound
  let ptr := paddingDesc m n bound
  let raw := paddedBase m n bound
  let hi := floor m n bound
  let input := paddingMemory m n bound old.mem
  have hWidth : Odd.RawSolverRAM.wordWidth m 1 n bound ≤ w :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..) : _ ≤ paddingWidth m n bound).trans ((le_max_left _ _).trans hw)
  have hW : 0 < l.width := by change 0 < (176 * integerWidthUnit (m + 2)) ^ 2; exact pow_pos (Nat.mul_pos (by decide) hBase) _
  have hD : pad + 24 = ptr := rfl
  have hR : ptr + OddPaddingRAM.count m = raw := rfl
  have hF : raw + OddPaddingRAM.count m = hi := rfl
  have hPrepRegs := Odd.RawSolverRAM.prepared_preprocess_registers e q (x.comap preprocessBank) hpRegs
  have hRaw := Odd.RawSolverRAM.prepared_preprocess_memory e q x.mem
    (fun i hRegion h => (hOld i (by change i < pad at h; omega) hRegion).trans
      (show input i = old.mem i from ite_eq_left (show i < pad from h)))
  have hKeys : (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ pad :=
    Odd.RawSolverRAM.keys_below_output m 1 n bound
  obtain ⟨z, hz, ⟨hPreLen, hPreColors, hPreFixed, hzUpper⟩, hzRegs⟩ :=
    ExecWithin.rename_post prep_inj (by
      obtain ⟨z', he, h⟩ := Odd.RawSolverRAM.exec_preprocess_framed e hb scramble
        (x.comap preprocessBank) hPrepRegs hRaw
      exact ⟨z', ExecWithin.mono_width Odd.RawSolverRAM.preprocessCode_width_independent he hWidth, h⟩)
  let preWord := Odd.RawSolverRAM.packetWord m 1 n bound (z.comap preprocessBank)
  let corrected := scramble ++ preWord
  let state := Odd.execute corrected Odd.solved
  let padded := corrected.flatMap expandMove
  have hSame : execute padded solved = state ∘ Odd.collapseSticker := Odd.execute_expandWord corrected Odd.solved
  have hAux (i : ℕ) (hlo : pad ≤ i) (hhi : i < hi) : z.mem i = input i :=
    (hzUpper i hlo).trans (hOld i hhi (.inr (hKeys.trans hlo)))
  have hDesc : Block.HoldsList ptr (OddPaddingRAM.addresses m pad) z.mem := by
    apply (padding_mem_addresses m n bound old.mem).frame
    intro i hlo hhi
    rw [OddPaddingRAM.addresses_length] at hhi
    exact hAux i (by omega) (by omega)
  have hDefault (i : Fin 24) : z.mem (pad + i.val) = (orbitTarget i).val :=
    (hAux _ (Nat.le_add_right ..) (by have := i.isLt; omega)).trans (padding_mem_default m n bound old.mem i)
  have hPadReg (j : Fin 8) : (z.comap paddingBank).regs j = paddingRegisters m n bound j :=
    (hzRegs _ (fun i => prep_before_pad i j)).trans (congrFun hpadRegs j)
  have hSpace : Core.Space l hi hd w :=
    (Core.allocate_space hd hu hW (by change raw + OddPaddingRAM.count m ≤ hi; omega)).mono hw
  have hFloor : hi ≤ l.origin := (Nat.le_add_right hi OrbitLookup.tableLength).trans hSpace.chooser.rareBelow
  have hRawBelow : 24 * (m * m) ≤ raw := (Odd.RawSolverRAM.colors_below_output m 1 n bound).trans
    (show pad ≤ raw by omega)
  have hFit : Fits w (raw + OddPaddingRAM.count m) := hSpace.chooser.selectorFits.of_le (by
    change hi ≤ SelectorLayout.wordLimit l.origin (m + 1)
    unfold SelectorLayout.wordLimit SelectorLayout.termStart DepthPass.selectorStart DepthPass.cacheStart
    omega)
  have hSix : Fits w 6 := by
    have h := hSpace.score
    unfold Scores.wordWidth at h
    exact (show 6 < 2 ^ 84 by decide).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨t, ht, ⟨hColors, htFrame⟩, htRegs⟩ := ExecWithin.rename_post pad_inj
    (OddPaddingRAM.exec (pad := pad) (ptr := ptr) (out := raw) hm state (z.comap paddingBank)
      ⟨hPadReg _, hPadReg _, hPadReg _, hPadReg _⟩ (hPadReg _)
      hDesc hR.le hRawBelow (by omega) hFit hSix hPreColors hDefault hPreFixed)
  have hCoreReg (j : Fin 265) : (t.comap solveBank).regs j = Core.initialRegs l hd j :=
    (htRegs _ (fun i => pad_before_solve i j)).trans
      ((hzRegs _ (fun i => prep_before_solve i j)).trans (congrFun hCore j))
  have hCoreRegs : Core.Registers l hi hd rank (t.comap solveBank) := by
    exact Core.initial_registers_of_regs l hi hd rank _ (funext hCoreReg)
  have hGeometry : Core.Geometry l hi policy hd rank t.mem :=
    Core.geometry_frame (raw := raw) (floor := hi) hd policy rank hg (fun i h =>
      (htFrame i (.inr h)).trans (hzUpper i (show pad ≤ i by omega)))
  let a := Selection.chooseRows policy l.unit padded (events l.unit l.width (activeDepths l.side l.active))
    (DepthSelection.alphabetList rank)
  obtain ⟨y, hy, ⟨mem, hRank, hMask, hWord, hDest, hLow⟩, hyRegs⟩ := ExecWithin.rename_post solve_inj
    (Core.exec l hd (Nat.succ_pos m) hu policy rank padded (t.comap solveBank) hCoreRegs hSpace hGeometry (hSame.symm ▸ hColors))
  let grid : List (Move (m + 1)) := (Core.jobs l hd).flatMap (GridEmitter.jobWord (GridRAM.parameters l.unit) l.grid mem)
  let repair := RepairRAM.repairWord m l.width (execute padded solved) rank.symm (rank ∘ a)
  let suffix := grid ++ repair
  have hSamples : samples m n bound rank y = a := by
    funext j
    change (if h : y.mem ((SelectorLayout.layout (m := m + 1) l.origin rank).ranks + j.val) < letters then
        rank.symm ⟨_, h⟩ else 1) = a j
    rw [show y.mem ((SelectorLayout.layout (m := m + 1) l.origin rank).ranks + j.val) = (rank (a j)).val from hRank j]
    exact (dite_eq_left (rank (a j)).isLt).trans (rank.symm_apply_apply _)
  have hPrefix : decodePrefix m n bound y = preWord := by
    unfold decodePrefix preWord Odd.RawSolverRAM.packetWord
    have hReg : (y.comap preprocessBank).regs = (z.comap preprocessBank).regs := funext fun i =>
      (hyRegs _ (fun j => (prep_before_solve i j).symm)).trans
        (htRegs _ (fun j => (prep_before_pad i j).symm))
    unfold Odd.RawSolverRAM.commonMoves Odd.RawSolverRAM.localMoves Odd.RawSolverRAM.winner
    rw [hReg]
    apply congrArg (Odd.assemblePackets _)
    funext j
    apply congrArg (Odd.PreprocessTable.localPacket bound)
    let addr := (Odd.RawSolverRAM.selectLayout m 1 n bound).dest + j.val
    have hb : addr < pad := by
      have hj := j.isLt
      dsimp [addr, pad, defaultBase, Odd.RawSolverRAM.outputBase, Odd.RawSolverRAM.replayLayout,
        Odd.RawSolverRAM.translateLayout]
      omega
    exact (hLow addr (hb.trans_le (show pad ≤ l.origin by omega))).trans (htFrame addr (.inl (by omega)))
  have hMoves := Core.moves l.grid hd (by omega : 2 ≤ m + 1) hu hW padded rank rates mem hMask
  have hAvoid (v : Move (m + 1)) (hv : v ∈ grid) : v.2.1.1 ≠ Fin.last (m + 1) :=
    GridEmitter.avoidsFor (GridRAM.parameters l.unit) l.grid hd hW mem (Fin.last m) le_rfl v hv
  have hSolve := Core.odd_word policy hm hu hW corrected a rank grid hPreFixed hMoves.1 hAvoid
  have cat (v w' : List (Odd.Move m)) (s : Odd.State m) : Odd.execute (v ++ w') s = Odd.execute w' (Odd.execute v s) := by
    unfold Odd.execute
    rw [eval_append]
    rfl
  have hExec : ExecWithin w code x y
      (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + Core.time l hd) := by
    simpa only [code, Nat.add_assoc] using hz.seq (ht.seq hy)
  refine ⟨y, suffix, hExec, hWord, hDest, ?_, ?_⟩
  · rw [hPrefix, hSamples]
    rw [List.append_assoc, cat, ← cat scramble preWord]
    exact hSolve
  · rw [hPrefix, hSamples]
    simp only [List.length_append, List.length_map, Nat.cast_add]
    have hSuffix : (suffix.length : ℝ) ≤ gridBudget (m + 1) l.unit l.width + 12688 * (m + 2) +
        144 * (m + 1) * l.width := by
      have h := hMoves.2
      change ((sampleRows a).length : ℝ) + suffix.length ≤ gridBudget (m + 1) l.unit l.width +
        12688 * (((m + 1 : ℕ) : ℝ) + 1) + 144 * ((m + 1 : ℕ) : ℝ) * l.width at h
      norm_num only [Nat.cast_add, Nat.cast_one] at h ⊢
      linarith only [h, (Nat.cast_nonneg (α := ℝ) (sampleRows a).length)]
    have hp : (preWord.length : ℝ) ≤ bound * (m + 1) := by exact_mod_cast hPreLen
    have hs : ((sampleOddRows a).length : ℝ) ≤ m * oddSampleWordBound := by exact_mod_cast sampleOddRows_length_le a
    have hb' : (bound : ℝ) * (m + 1) ≤ bound * (m + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg bound)
    have hs' : (m : ℝ) * oddSampleWordBound ≤ (m + 2) * oddSampleWordBound :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg oddSampleWordBound)
    linarith only [hSuffix, hp, hs, hb', hs']

def timeCoeff (bound : ℕ) : ℕ := 29 * (Odd.PreprocessTable.commonWords bound).length + 750 + Core.timeCoeff

private theorem width_add (w prior constant extra a b : ℕ)
    (hprior : prior ≤ 64 + 2 * a + constant) (hle : a ≤ b)
    (hw : w ≤ prior + 2 * b + 8 + extra + 1920265 * b + 3) :
    w ≤ constant + extra + 1920269 * b + 75 := by omega

theorem bounds_eventually (n bound : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let l := layout m n bound
      0 < m ∧ 0 < integerWidthUnitFor defaultBits (m + 2) ∧ 0 < integerWidthUnit (m + 2) ∧
        Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + Core.time l (Nat.le_succ m) ≤
          timeCoeff bound * (m + 2) ^ 2 ∧
        wordWidth m n bound ≤ (Odd.RawSolverRAM.constantWords n bound + 3).log2 + Core.extraWords.log2 +
          1920269 * ((m + 2).log2 + 1) + 75 ∧
        gridBudget (m + 1) l.unit l.width + ((bound : ℝ) + 12688 + oddSampleWordBound) * (m + 2) + 144 * (m + 1) * l.width ≤
          (moveCoefficient + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let K : ℝ := (bound : ℝ) + 12688 + oddSampleWordBound
  let c : ℝ := moveCoefficient + ε / 2
  let δ : ℝ := (ε / 2) / c
  have hc : 0 < c := by unfold c moveCoefficient; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hunit : Tendsto (fun m : ℕ => m + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right ..) tendsto_id
  filter_upwards [hx.eventually (realGridBudget_eventually (K + sampleWordBound) c
      (by dsimp [c]; linarith [stage_width_coefficient])),
    hunit.eventually integerWidthUnit_admissible, hs.eventually radix_time_eventually,
    ((widthUnitFor_tendsto (b := defaultBits) (by decide)).comp hx).eventually_gt_atTop 0,
    Slotnet59.padding_negligible δ hδ, eventually_gt_atTop (0 : ℕ)] with m hbudget hwidth hsort hu hpadding hm
  let l := layout m n bound
  have hbase := hwidth.1
  have hW : 0 < l.width := pow_pos (Nat.mul_pos (by decide) hbase) _
  have hu' : 0 < l.unit := by
    change 0 < widthUnitFor defaultBits ((m : ℝ) + 2) at hu
    rw [show (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) by simp] at hu
    change 0 < integerWidthUnitFor defaultBits (m + 2)
    simpa only [widthUnitFor, Nat.floor_natCast] using hu
  have hsort' := hsort (activeDepths l.side l.active)
  have hgrid : Core.gridTime l (Nat.le_succ m) ≤ Core.gridCoeff * (m + 2) ^ 2 :=
    Core.gridTime_le (Nat.le_succ m) hu' hW hsort'
  have htime := Core.time_le l (Nat.le_succ m) hgrid
  change Core.time l (Nat.le_succ m) ≤ Core.timeCoeff * (m + 2) ^ 2 at htime
  have hTime := Nat.add_le_add (Rubik.Cube.Slotnet61.OddRAM.preprocessingTime_le m bound) htime
  have hPrior := Odd.RawSolverRAM.wordWidth_le (m := m) (n := n) (bound := bound) (w := 1) (by decide) hm
    ((Nat.le_log2 (Nat.succ_ne_zero m)).mpr (by omega))
  have hLog : (m + 1).log2 ≤ (m + 2).log2 :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega : m + 1 ≠ 0)).trans (by omega))
  have hw := Core.logarithmic_width (raw := paddedBase m n bound) (Nat.le_succ m)
    (Rubik.Cube.Slotnet61.OddRAM.padding_width_fits m n bound) hgrid
  change wordWidth m n bound ≤ _ at hw
  unfold paddingWidth at hw
  have hWidth' := width_add _ (Odd.RawSolverRAM.wordWidth m 1 n bound) _ Core.extraWords.log2
    ((m + 1).log2 + 1) ((m + 2).log2 + 1) hPrior (Nat.add_le_add_right hLog _) hw
  refine ⟨hm, hu', hbase, (by simpa only [timeCoeff, Nat.add_mul] using hTime), hWidth', ?_⟩
  let x : ℝ := (m : ℝ) + 2
  have hmx : ((m + 1 : ℕ) : ℝ) ≤ x := by unfold x; push_cast; linarith
  have hB := gridBudget_le_real hmx K
  have hX : x = ((m + 2 : ℕ) : ℝ) := by unfold x; simp
  rw [show widthUnitFor BlockBudget.bits x = l.unit by rw [hX, widthUnitFor, Nat.floor_natCast]; rfl,
    show superWidth x = l.width by unfold superWidth denseWidth; rw [hX, widthUnit_natCast]; rfl] at hB
  let side : ℝ := 2 * ((m : ℝ) + 1) + 1
  have hfactor : c * (1 + δ) = moveCoefficient + ε := by
    change c * (1 + (ε / 2) / c) = _
    rw [mul_add, mul_one, mul_comm c, div_mul_cancel₀ _ hc.ne']
    unfold c
    ring
  calc
    _ ≤ c * (2 * x) ^ 2 / lg (2 * x) := (by push_cast at hB; exact hB.trans hbudget)
    _ ≤ c * ((1 + δ) * side ^ 2 / lg side) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hpadding hc.le
    _ = _ := by rw [← mul_div_assoc, ← mul_assoc, hfactor]

end Rubik.Cube.Slotnet61.Lookahead.OddRAM
