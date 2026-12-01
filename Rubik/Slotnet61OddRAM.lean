module

public import Rubik.Slotnet61GeometryImage
public import Rubik.Slotnet61CoreWidth
public import Rubik.Slotnet61CoreOdd
public import Rubik.Slotnet61OddPaddingRAM
public import Rubik.OddRawRAMInput
public import Rubik.OddRawRAMBounds
import Mathlib.Tactic

/-! The raw odd-cube solver uses the same deterministic center program on
the ordinary depths, with an inactive final row and column. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.OddRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass CoreRAM Network Filter
open Rubik.Cube.Odd (expandMove collapseMove)

attribute [local irreducible] letters CoreRAM.extraWords CoreRAM.timeCoeff

def preprocessBank (i : Fin 137) : Fin 410 := Fin.castAdd 273 i
def paddingBank (i : Fin 8) : Fin 410 := Fin.natAdd 137 (Fin.castAdd 265 i)
def solveBank (i : Fin 265) : Fin 410 := Fin.natAdd 137 (Fin.natAdd 8 i)

def code : Code .standard 410 := .seq (Odd.RawSolverRAM.preprocessCode.rename preprocessBank)
  (.seq (IndexedCopyRAM.code.rename paddingBank) (CoreRAM.code.rename solveBank))

def defaultBase (m n bound : ℕ) := Odd.RawSolverRAM.outputBase m 1 n bound
def paddingDesc (m n bound : ℕ) := defaultBase m n bound + 24
def paddedBase (m n bound : ℕ) := paddingDesc m n bound + OddPaddingRAM.count m
def floor (m n bound : ℕ) := paddedBase m n bound + OddPaddingRAM.count m

noncomputable def layout (m n bound : ℕ) : CoreRAM.Layout :=
  allocate (m + 1) m (paddedBase m n bound) (floor m n bound) (Nat.le_succ _)

def paddingWidth (m n bound : ℕ) :=
  Odd.RawSolverRAM.wordWidth m 1 n bound + 2 * ((m + 2).log2 + 1) + 8

noncomputable def wordWidth (m n bound : ℕ) : ℕ :=
  CoreRAM.wordWidth (layout m n bound) (Nat.le_succ _) (paddingWidth m n bound)

def paddingRegisters (m n bound : ℕ) (i : Fin 8) : ℕ :=
  if i = IndexedCopyRAM.limit then OddPaddingRAM.count m
  else if i = IndexedCopyRAM.source then paddingDesc m n bound
  else if i = IndexedCopyRAM.dest then paddedBase m n bound
  else if i = IndexedCopyRAM.one then 1 else 0

def paddingMemory (m n bound : ℕ) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if a < defaultBase m n bound then mem a
  else if h : a < paddingDesc m n bound then
    (orbitTarget ⟨a - defaultBase m n bound, by unfold paddingDesc at h; omega⟩).val
  else ((OddPaddingRAM.addresses m (defaultBase m n bound))[a - paddingDesc m n bound]?).getD 0

noncomputable def prepare {m n : ℕ} (bound : ℕ) (e : Odd.Sticker 1 ≃ Fin n)
    (rank : EvenWires ≃ Fin letters) (q : Odd.State m) : Data 410 :=
  let z := Odd.RawSolverRAM.prepare 1 bound e q
  let l := layout m n bound
  let input := paddingMemory m n bound z.mem
  ⟨Fin.append z.regs (Fin.append (paddingRegisters m n bound) (CoreRAM.initialRegs l (Nat.le_succ _))),
    CoreRAM.initialMemory (raw := paddedBase m n bound) (floor := floor m n bound) (Nat.le_succ m) rank input⟩

private theorem prep_inj : Function.Injective preprocessBank := Fin.castAdd_injective 137 273
private theorem pad_inj : Function.Injective paddingBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem solve_inj : Function.Injective solveBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel (congrArg Fin.val h)))

private theorem prep_before_pad (i : Fin 137) (j : Fin 8) : preprocessBank i ≠ paddingBank j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = 137 + j.val at h
  have := i.isLt
  omega

private theorem prep_before_solve (i : Fin 137) (j : Fin 265) : preprocessBank i ≠ solveBank j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = 137 + (8 + j.val) at h
  have := i.isLt
  omega

private theorem pad_before_solve (i : Fin 8) (j : Fin 265) : paddingBank i ≠ solveBank j := by
  intro he
  have h := congrArg Fin.val he
  change 137 + i.val = 137 + (8 + j.val) at h
  have := i.isLt
  omega

def decodePrefix (m n bound : ℕ) (y : Data 410) : List (Odd.Move m) :=
  Odd.RawSolverRAM.packetWord m 1 n bound (y.comap preprocessBank)

noncomputable def samples (m n bound : ℕ) (rank : EvenWires ≃ Fin letters) (y : Data 410) :
    Fin (m + 1) → EvenWires := fun j =>
  let k := y.mem ((DepthPass.layout (m := m + 1) (layout m n bound).origin rank).ranks + j.val)
  if h : k < letters then rank.symm ⟨k, h⟩ else 1

private theorem padding_mem_default (m n bound : ℕ) (mem : ℕ → ℕ) (k : Fin 24) :
    paddingMemory m n bound mem (defaultBase m n bound + k.val) = (orbitTarget k).val := by
  have h : defaultBase m n bound + k.val < paddingDesc m n bound := Nat.add_lt_add_left k.isLt _
  simp only [paddingMemory, not_lt.mpr (Nat.le_add_right ..), ite_false, dite_eq_left h, Nat.add_sub_cancel_left, Fin.eta]

private theorem padding_mem_addresses (m n bound : ℕ) (mem : ℕ → ℕ) :
    Block.HoldsList (paddingDesc m n bound) (OddPaddingRAM.addresses m (defaultBase m n bound))
      (paddingMemory m n bound mem) := by
  intro i
  have h : paddingDesc m n bound ≤ paddingDesc m n bound + i.val := Nat.le_add_right ..
  have h' : defaultBase m n bound ≤ paddingDesc m n bound + i.val := (Nat.le_add_right ..).trans h
  change paddingMemory m n bound mem (paddingDesc m n bound + i.val) =
    (OddPaddingRAM.addresses m (defaultBase m n bound))[i.val]
  simp only [paddingMemory, not_lt.mpr h', ite_false, dite_eq_right (not_lt.mpr h), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem i.isLt, Option.getD_some]

set_option maxHeartbeats 1000000 in
theorem exec_from {m n bound w : ℕ} (hm : 0 < m) (hu : 0 < integerWidthUnit (m + 2))
    (e : Odd.Sticker 1 ≃ Fin n) (hb : Odd.exceptionalConstant ≤ bound) (rank : EvenWires ≃ Fin letters)
    (hw : wordWidth m n bound ≤ w)
    (scramble : List (Odd.Move m)) (x : Data 410)
    (hpRegs : (x.comap preprocessBank).regs = (Odd.RawSolverRAM.prepare 1 bound e
      (Odd.execute scramble Odd.solved)).regs)
    (hpadRegs : (x.comap paddingBank).regs = paddingRegisters m n bound)
    (hCore : (x.comap solveBank).regs = CoreRAM.initialRegs (layout m n bound) (Nat.le_succ m))
    (hOld : ∀ a < floor m n bound,
      (a < CenterSolverRAM.headerBase m ∨ (Odd.RawSolverRAM.selectLayout m 1 n bound).keys ≤ a) →
      x.mem a = paddingMemory m n bound
      (Odd.RawSolverRAM.prepare 1 bound e (Odd.execute scramble Odd.solved)).mem a)
    (hg : CoreRAM.Geometry (layout m n bound) (Nat.le_succ m) rank x.mem) :
    let l := layout m n bound
    let q := Odd.execute scramble Odd.solved
    ∃ (y : Data 410) (suffix : List (Move (m + 1))), ExecWithin w code x y
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) +
          CoreRAM.time l (Nat.le_succ m)) ∧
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
  let alphabet := List.ofFn rank.symm
  have hWidth : Odd.RawSolverRAM.wordWidth m 1 n bound ≤ w :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..) : _ ≤ paddingWidth m n bound).trans ((le_max_left _ _).trans hw)
  have hW : 0 < l.width := by change 0 < (176 * integerWidthUnit (m + 2)) ^ 2; positivity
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
  have hSpace : CoreRAM.Space l hd w :=
    (allocate_space hd (by change raw + OddPaddingRAM.count m ≤ hi; omega)).mono hw
  have hFloor : hi ≤ l.origin := (Nat.le_add_right hi OrbitLookup.tableLength).trans hSpace.chooser.tableBelow
  have hRawBelow : 24 * (m * m) ≤ raw := (Odd.RawSolverRAM.colors_below_output m 1 n bound).trans
    (show pad ≤ raw by omega)
  have hFit : Fits w (raw + OddPaddingRAM.count m) := hSpace.chooser.selectorFits.of_le (by
    change hi ≤ DepthPass.wordLimit l.origin (m + 1)
    unfold DepthPass.wordLimit DepthPass.termStart DepthPass.selectorStart DepthPass.cacheStart
    omega)
  have hSix : Fits w 6 := by
    have h := hSpace.score
    unfold scoreWordWidth at h
    exact (show 6 < 2 ^ 84 by decide).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨t, ht, ⟨hColors, htFrame⟩, htRegs⟩ := ExecWithin.rename_post pad_inj
    (OddPaddingRAM.exec (pad := pad) (ptr := ptr) (out := raw) hm state (z.comap paddingBank)
      ⟨hPadReg _, hPadReg _, hPadReg _, hPadReg _⟩ (hPadReg _)
      hDesc hR.le hRawBelow (by omega) hFit hSix hPreColors hDefault hPreFixed)
  have hCoreReg (j : Fin 265) : (t.comap solveBank).regs j = CoreRAM.initialRegs l hd j :=
    (htRegs _ (fun i => pad_before_solve i j)).trans
      ((hzRegs _ (fun i => prep_before_solve i j)).trans (congrFun hCore j))
  have hCoreRegs : CoreRAM.Registers l hd rank (t.comap solveBank) := by
    exact initial_registers_of_regs l hd rank _ (funext hCoreReg)
  have hGeometry : CoreRAM.Geometry l hd rank t.mem :=
    geometry_frame (raw := raw) (floor := hi) hd rank hg (fun i h =>
      (htFrame i (.inr h)).trans (hzUpper i (show pad ≤ i by omega)))
  have hn : alphabet.length = letters := List.length_ofFn
  have hGet (i : Fin alphabet.length) : alphabet.get i = rank.symm (i.cast hn) := by
    change (List.ofFn rank.symm)[i.val] = _
    rw [List.getElem_ofFn]
    rfl
  have hAll (p : EvenWires) : p ∈ alphabet := List.mem_ofFn.mpr ⟨rank p, rank.symm_apply_apply _⟩
  let a := assignment l.unit padded (blocks l) alphabet
  obtain ⟨y, hy, ⟨mem, hRank, hMask, hWord, hDest, hLow⟩, hyRegs⟩ := ExecWithin.rename_post solve_inj
    (CoreRAM.exec l hd (by exact Nat.succ_pos m) hu rank alphabet hn (List.nodup_ofFn_ofInjective rank.symm.injective)
      hGet padded (t.comap solveBank) hCoreRegs hSpace hGeometry (hSame.symm ▸ hColors))
  let grid : List (Move (m + 1)) := (jobs l hd).flatMap (GridEmitter.wordFor l.grid mem)
  let repair := RepairRAM.repairWord m l.width (execute padded solved) rank.symm (rank ∘ a)
  let suffix := grid ++ repair
  have hSamples : samples m n bound rank y = a := by
    funext j
    change (if h : y.mem ((DepthPass.layout (m := m + 1) l.origin rank).ranks + j.val) < letters then
        rank.symm ⟨_, h⟩ else 1) = a j
    rw [show y.mem ((DepthPass.layout (m := m + 1) l.origin rank).ranks + j.val) = (rank (a j)).val from hRank j]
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
  have hMoves := CoreRAM.moves l.grid hd (by omega : 2 ≤ m + 1) hu hW padded rank alphabet hAll mem hMask
  have hAvoid (v : Move (m + 1)) (hv : v ∈ grid) : v.2.1.1 ≠ Fin.last (m + 1) :=
    GridEmitter.avoids l.grid hd hW mem (Fin.last m) le_rfl v hv
  have hSolve := CoreRAM.odd_word hm hu hW corrected a rank grid hPreFixed hMoves.1 hAvoid
  have cat (v w' : List (Odd.Move m)) (s : Odd.State m) : Odd.execute (v ++ w') s = Odd.execute w' (Odd.execute v s) := by
    unfold Odd.execute
    rw [eval_append]
    rfl
  have hExec : ExecWithin w code x y
      (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + CoreRAM.time l hd) := by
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

theorem exec {m n bound : ℕ} (hm : 0 < m) (hu : 0 < integerWidthUnit (m + 2))
    (e : Odd.Sticker 1 ≃ Fin n) (hb : Odd.exceptionalConstant ≤ bound) (rank : EvenWires ≃ Fin letters)
    (scramble : List (Odd.Move m)) :
    let l := layout m n bound
    let q := Odd.execute scramble Odd.solved
    ∃ (y : Data 410) (suffix : List (Move (m + 1))), ExecWithin (wordWidth m n bound) code (prepare bound e rank q) y
        (Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) +
          CoreRAM.time l (Nat.le_succ m)) ∧
      Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
      let word := decodePrefix m n bound y ++ sampleOddRows (samples m n bound rank y) ++ suffix.map collapseMove
      Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ gridBudget (m + 1) l.unit l.width +
        ((bound : ℝ) + 12688 + oddSampleWordBound) * (m + 2) + 144 * (m + 1) * l.width := by
  intro l q
  let x := prepare bound e rank q
  let old := Odd.RawSolverRAM.prepare 1 bound e q
  let hd : m ≤ m + 1 := Nat.le_succ m
  let input := paddingMemory m n bound old.mem
  have hpRegs : (x.comap preprocessBank).regs = old.regs :=
    append_registers_left old.regs (Fin.append (paddingRegisters m n bound) (CoreRAM.initialRegs l hd)) x.mem
  have hCombined : (x.comap (Fin.natAdd 137)).regs =
      Fin.append (paddingRegisters m n bound) (CoreRAM.initialRegs l hd) :=
    append_registers_right old.regs (Fin.append (paddingRegisters m n bound) (CoreRAM.initialRegs l hd)) x.mem
  have hpadRegs : (x.comap paddingBank).regs = paddingRegisters m n bound := by
    funext i
    exact (congrFun hCombined (Fin.castAdd 265 i)).trans
      (Fin.append_left (paddingRegisters m n bound) (CoreRAM.initialRegs l hd) i)
  have hCore : (x.comap solveBank).regs = CoreRAM.initialRegs l hd := by
    funext i
    exact (congrFun hCombined (Fin.natAdd 8 i)).trans
      (Fin.append_right (paddingRegisters m n bound) (CoreRAM.initialRegs l hd) i)
  exact exec_from hm hu e hb rank le_rfl scramble x hpRegs hpadRegs hCore
    (fun a ha _ => initialMemory_input (raw := paddedBase m n bound) hd rank input ha)
    (initial_geometry (raw := paddedBase m n bound) (floor := floor m n bound) hd hu rank input)

def timeCoeff (bound : ℕ) : ℕ := 29 * (Odd.PreprocessTable.commonWords bound).length + 750 + CoreRAM.timeCoeff

theorem preprocessingTime_le (m bound : ℕ) :
    Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) ≤
      (29 * (Odd.PreprocessTable.commonWords bound).length + 750) * (m + 2) ^ 2 := by
  let count := (Odd.PreprocessTable.commonWords bound).length
  let sq := (m + 2) ^ 2
  have hm : m ≤ sq := (show m ≤ m + 2 by omega).trans (by
    unfold sq; rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  have hm' : m * m ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hn : (m + 1) * (m + 1) ≤ sq := by unfold sq; rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hPos : 1 ≤ sq := pow_pos (by omega : 0 < m + 2) _
  have h := Nat.mul_le_mul_left count (show 12 * m + 17 ≤ 29 * sq by omega)
  rw [show count * (29 * sq) = (29 * count) * sq by ring] at h
  let tail := 24 * m + 30 + (1 + (497 * (m * m) + 2)) + (8 * (24 * ((m + 1) * (m + 1))) + 2)
  have hTail : tail ≤ 750 * sq := by
    unfold tail
    omega
  change _ ≤ (29 * count + 750) * sq
  calc
    _ = count * (12 * m + 17) + tail := by
      unfold Odd.RawSolverRAM.preprocessingTime OddPaddingRAM.count OddPaddingRAM.side count tail
      ring
    _ ≤ 29 * count * sq + 750 * sq := Nat.add_le_add h hTail
    _ = _ := by rw [Nat.add_mul]

theorem padding_width_fits (m n bound : ℕ) : Fits (paddingWidth m n bound) (floor m n bound) := by
  let W := paddingWidth m n bound
  let V := Odd.RawSolverRAM.wordWidth m 1 n bound
  let b := (m + 2).log2 + 1
  have hx : m + 2 < 2 ^ b := nat_fits_at_log _
  have hm : (m + 1) * (m + 1) ≤ (m + 2) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hp : 1 ≤ (m + 2) ^ 2 := pow_pos (by omega : 0 < m + 2) _
  have hf : floor m n bound ≤ defaultBase m n bound + 72 * (m + 2) ^ 2 := by
    change defaultBase m n bound + 24 + 24 * ((m + 1) * (m + 1)) + 24 * ((m + 1) * (m + 1)) ≤ _
    omega
  have hs : 72 * (m + 2) ^ 2 < 2 ^ (7 + 2 * b) := by
    rw [pow_add, Nat.mul_comm 2, pow_mul]
    exact Nat.mul_lt_mul_of_le_of_lt (by decide) (Nat.pow_lt_pow_left hx (by decide)) (by decide)
  have h' : V ≤ W - 1 := by change V ≤ V + 2 * b + 8 - 1; omega
  have h'' : 7 + 2 * b ≤ W - 1 := by change _ ≤ V + 2 * b + 8 - 1; omega
  have hOld : defaultBase m n bound < 2 ^ (W - 1) :=
    (Odd.RawSolverRAM.outputBase_fits m 1 n bound).trans_le (Nat.pow_le_pow_right (by decide) h')
  have hNew := hs.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h'')
  have he : 2 ^ W = 2 ^ (W - 1) + 2 ^ (W - 1) := by
    have hW : 1 ≤ W := by change 1 ≤ V + 2 * b + 8; omega
    calc
      _ = 2 ^ ((W - 1) + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hW).symm
      _ = _ := by rw [pow_succ, Nat.mul_two]
  change floor m n bound < 2 ^ W
  rw [he]
  omega

private theorem width_add (w prior constant extra a b : ℕ)
    (hprior : prior ≤ 64 + 2 * a + constant) (hle : a ≤ b)
    (hw : w ≤ prior + 2 * b + 8 + extra + 3728 * b + 3) :
    w ≤ constant + extra + 3732 * b + 75 := by omega

theorem bounds_eventually (n bound : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      let l := layout m n bound
      0 < m ∧ 0 < integerWidthUnit (m + 2) ∧
        Odd.RawSolverRAM.preprocessingTime m bound + (8 * OddPaddingRAM.count m + 2) + CoreRAM.time l (Nat.le_succ m) ≤
          timeCoeff bound * (m + 2) ^ 2 ∧
        wordWidth m n bound ≤ (Odd.RawSolverRAM.constantWords n bound + 3).log2 + CoreRAM.extraWords.log2 +
          3732 * ((m + 2).log2 + 1) + 75 ∧
        gridBudget (m + 1) l.unit l.width + ((bound : ℝ) + 12688 + oddSampleWordBound) * (m + 2) + 144 * (m + 1) * l.width ≤
          (13884 / 1000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  let K : ℝ := (bound : ℝ) + 12688 + oddSampleWordBound
  let c : ℝ := 13884 / 1000 + ε / 2
  let δ : ℝ := (ε / 2) / c
  have hc : 0 < c := by unfold c; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hx : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ => m + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hunit : Tendsto (fun m : ℕ => m + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right ..) tendsto_id
  filter_upwards [hx.eventually (realGridBudget_eventually (K + sampleWordBound) (ε / 2) (by positivity)),
    hunit.eventually integerWidthUnit_admissible, hs.eventually gridSortTime_eventually,
    Slotnet59.padding_negligible δ hδ, eventually_gt_atTop (0 : ℕ)] with m hbudget hwidth hsort hpadding hm
  let l := layout m n bound
  have hu := hwidth.1
  have hW : 0 < l.width := by change 0 < (176 * integerWidthUnit (m + 2)) ^ 2; positivity
  have hSort : gridSortTime l.unit l.width (activeDepths (m + 1) m) ≤ 447801 * (m + 2) ^ 2 :=
    hsort (activeDepths (m + 1) m)
  have htime : CoreRAM.time l (Nat.le_succ m) ≤ CoreRAM.timeCoeff * (m + 2) ^ 2 :=
    CoreRAM.time_le l (Nat.le_succ m) hu hW hSort
  have ht := Nat.add_le_add (preprocessingTime_le m bound) htime
  have hPrior := Odd.RawSolverRAM.wordWidth_le (m := m) (n := n) (bound := bound) (w := 1) (by decide) hm
    ((Nat.le_log2 (Nat.succ_ne_zero m)).mpr (by omega))
  have hLog : (m + 1).log2 ≤ (m + 2).log2 :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega : m + 1 ≠ 0)).trans (by omega))
  have hw := CoreRAM.logarithmic_width (raw := paddedBase m n bound) (Nat.le_succ m) hu
    (padding_width_fits m n bound) (CoreRAM.gridTime_le (Nat.le_succ m) hu hSort)
  change wordWidth m n bound ≤ _ at hw
  unfold paddingWidth at hw
  have hWidth' := width_add _ (Odd.RawSolverRAM.wordWidth m 1 n bound) _ CoreRAM.extraWords.log2
    ((m + 1).log2 + 1) ((m + 2).log2 + 1) hPrior (Nat.add_le_add_right hLog _) hw
  refine ⟨hm, hu, (by simpa only [timeCoeff, Nat.add_mul] using ht), hWidth', ?_⟩
  let x : ℝ := (m : ℝ) + 2
  have hmx : ((m + 1 : ℕ) : ℝ) ≤ x := by unfold x; push_cast; linarith
  have hB := gridBudget_le_real hmx K
  have hX : x = ((m + 2 : ℕ) : ℝ) := by unfold x; simp
  rw [show widthUnit x = l.unit by rw [hX, widthUnit_natCast]; rfl,
    show superWidth x = l.width by unfold superWidth denseWidth; rw [hX, widthUnit_natCast]; rfl] at hB
  let side : ℝ := 2 * ((m : ℝ) + 1) + 1
  have hfactor : c * (1 + δ) = 13884 / 1000 + ε := by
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

theorem solve_eventually {n bound : ℕ} (e : Odd.Sticker 1 ≃ Fin n) (hb : Odd.exceptionalConstant ≤ bound)
    (rank : EvenWires ≃ Fin letters) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      let l := layout m n bound
      let q := Odd.execute scramble Odd.solved
      ∃ (y : Data 410) (suffix : List (Move (m + 1))),
        ExecWithin (wordWidth m n bound) code (prepare bound e rank q) y (timeCoeff bound * (m + 2) ^ 2) ∧
        wordWidth m n bound ≤ (Odd.RawSolverRAM.constantWords n bound + 3).log2 + CoreRAM.extraWords.log2 +
          3732 * ((m + 2).log2 + 1) + 75 ∧
        Block.HoldsList l.output (suffix.map ColumnTurnsRAM.encodeMove) y.mem ∧
        y.regs (solveBank CoreRAM.dest) = l.output + suffix.length ∧
        let word := decodePrefix m n bound y ++ sampleOddRows (samples m n bound rank y) ++ suffix.map collapseMove
        Odd.execute word q = Odd.solved ∧ (word.length : ℝ) ≤ (13884 / 1000 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) := by
  filter_upwards [bounds_eventually n bound ε hε] with m h
  intro scramble
  obtain ⟨hm, hu, htime, hw, hmoves⟩ := h
  obtain ⟨y, suffix, run, hword, hdest, hsolve, hlength⟩ := exec hm hu e hb rank scramble
  exact ⟨y, suffix, run.mono htime, hw, hword, hdest, hsolve, hlength.trans hmoves⟩

end Rubik.Cube.Slotnet61.OddRAM
