module

public import Rubik.Slotnet61GridShape
public import Rubik.Slotnet61GridHeaderWriter
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Expand a strip and stage shape into the sequence of grid headers. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridStageHeaders

open Cslib.WordRAM

def bank (r : Fin 24) : Fin 35 := Fin.castAdd 11 r
abbrev index : Fin 35 := 24
abbrev limit : Fin 35 := 25
abbrev blockCount : Fin 35 := 26
abbrev lo : Fin 35 := 27
abbrev size : Fin 35 := 28
abbrev width : Fin 35 := 29
abbrev consumed : Fin 35 := 30
abbrev remaining : Fin 35 := 31
abbrev one := bank GridHeaderWriter.one
abbrev dest := bank GridHeaderWriter.dest
abbrev first := bank GridHeaderWriter.first
abbrev height := bank GridHeaderWriter.height
abbrev frame := bank GridHeaderWriter.frame

def coords : Code .standard 35 := ram[
  consumed ← index * width;
  first ← lo + consumed;
  remaining ← size - consumed;
  frame ← index ]

def clamp : Code .standard 35 :=
  .branch (.lt width remaining) (ram[height ← width]) (ram[height ← remaining])

def writeBlock : Code .standard 35 :=
  .seq coords (.seq clamp (GridHeaderWriter.blockCode.rename bank))

def step : Code .standard 35 :=
  .seq (.branch (.lt index blockCount) writeBlock (GridHeaderWriter.padCode.rename bank))
    (ram[index ← index + one])

def code : Code .standard 35 := .loop (.lt index limit) step

def row (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ) (i : Fin 61) (j : ℕ) : List ℕ :=
  (GridShape.jobAt hd l.unit l.superWidth k i j).elim []
    (fun job => (GridHeaders.fields l job).map Prod.snd)

theorem row_eq (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ) (i : Fin 61) (j : ℕ) :
    row l hd k i j = ((GridJobs.stageJobs hd l.unit l.superWidth k i)[j]?).elim []
      (fun job => (GridHeaders.fields l job).map Prod.snd) := by
  simp only [row, GridShape.jobAt_eq]

theorem stage_length {m d : ℕ} (hd : d ≤ m) (u W k : ℕ) (i : Fin 61) :
    (GridJobs.stageJobs hd u W k i).length =
      let n := stripHeight d W k / substripWidth i u + 1
      n + OneTurnStage.padding n := by
  simp only [GridJobs.stageJobs, List.length_append, List.length_map, List.length_zipIdx,
    List.length_replicate, stripBlocks_length]

structure Registers (x : Data 35) (l : GridStep.Layout) (k : ℕ) (i : Fin 61) : Prop where
  blocks : x.regs blockCount = stripHeight l.active l.superWidth k / substripWidth i l.unit + 1
  limits : x.regs limit = x.regs blockCount + OneTurnStage.padding (x.regs blockCount)
  firstDepth : x.regs lo = stripStart l.active l.superWidth k
  rowCount : x.regs size = stripHeight l.active l.superWidth k
  blockWidth : x.regs width = substripWidth i l.unit
  common : GridHeaderWriter.Common (x.comap bank) l k
  const4 : x.regs (bank GridHeaderWriter.four) = 4
  const18 : x.regs (bank GridHeaderWriter.eighteen) = 18
  maskBase : x.regs (bank GridHeaderWriter.masks) = l.masks
  tempBase : x.regs (bank GridHeaderWriter.temp) = l.temp
  recordBase : x.regs (bank GridHeaderWriter.records) = l.records
  stageID : x.regs (bank GridHeaderWriter.stage) = i.val
  keyBits : x.regs (bank GridHeaderWriter.bits) = GridJobs.bits l.side l.unit i
  padTag : x.regs (bank GridHeaderWriter.padTurn) = GridStep.padTag i

private theorem Registers.frame {x y : Data 35} {l : GridStep.Layout} {k : ℕ} {i : Fin 61}
    (hr : Registers x l k i)
    (h : ∀ j : Fin 35, (1 ≤ j.val ∧ j.val ≤ 12) ∨ (16 ≤ j.val ∧ j.val ≤ 17) ∨
      (25 ≤ j.val ∧ j.val ≤ 29) → y.regs j = x.regs j) : Registers y l k i := by
  have hbc := h blockCount (by decide)
  obtain ⟨a, b, c, d, e, f⟩ := hr.common
  refine ⟨hbc.trans hr.blocks, ?_, (h lo (by decide)).trans hr.firstDepth,
    (h size (by decide)).trans hr.rowCount, (h width (by decide)).trans hr.blockWidth, ?_,
    (h _ (by decide)).trans hr.const4, (h _ (by decide)).trans hr.const18,
    (h _ (by decide)).trans hr.maskBase, (h _ (by decide)).trans hr.tempBase,
    (h _ (by decide)).trans hr.recordBase, (h _ (by decide)).trans hr.stageID,
    (h _ (by decide)).trans hr.keyBits, (h _ (by decide)).trans hr.padTag⟩
  · rw [h limit (by decide), hbc, hr.limits]
  · exact ⟨(h _ (by decide)).trans a, (h _ (by decide)).trans b, (h _ (by decide)).trans c,
      (h _ (by decide)).trans d, (h _ (by decide)).trans e, (h _ (by decide)).trans f⟩

structure Space (w : ℕ) (l : GridStep.Layout) (i : Fin 61) : Prop where
  dim : Fits w l.side
  input : Fits w (l.masks + l.side * l.side)
  scratch : Fits w (l.temp + l.side)
  sentinel : Fits w (2 ^ substripWidth i l.unit)
  dispatch : Fits w 244

private theorem bank_inj : Function.Injective bank := Fin.castAdd_injective 24 11

private theorem outside_bank (j : Fin 35) (hj : 24 ≤ j.val) : ∀ i, bank i ≠ j := by
  intro i he
  have hv := congrArg Fin.val he
  change i.val = j.val at hv
  have := i.isLt
  omega

private theorem frame_call {x y : Data 35}
    (hsmall : ∀ j : Fin 24, 0 < j.val → j.val < 18 → (y.comap bank).regs j = (x.comap bank).regs j)
    (hlarge : ∀ j, (∀ i, bank i ≠ j) → y.regs j = x.regs j)
    (j : Fin 35) (hj : (1 ≤ j.val ∧ j.val ≤ 12) ∨ (16 ≤ j.val ∧ j.val ≤ 17) ∨
      (25 ≤ j.val ∧ j.val ≤ 29)) : y.regs j = x.regs j := by
  by_cases h : j.val < 24
  · let j' : Fin 24 := ⟨j.val, h⟩
    have he : bank j' = j := Fin.ext rfl
    have h' := hsmall j' (by change 0 < j.val; omega) (by change j.val < 18; omega)
    change y.regs (bank j') = x.regs (bank j') at h'
    simpa only [he] using h'
  · exact hlarge j (outside_bank j (by omega))

def rowFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ) (i : Fin 61) (j : ℕ) : List ℕ :=
  (GridShape.jobAtFor hd cfg.width l.superWidth k i j).elim []
    (fun job => (GridHeaders.fieldsFor cfg l job).map Prod.snd)

theorem row_eqFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ) (i : Fin 61) (j : ℕ) :
    rowFor cfg l hd k i j = ((GridJobs.stageJobsFor hd cfg.width l.superWidth k i)[j]?).elim []
      (fun job => (GridHeaders.fieldsFor cfg l job).map Prod.snd) := by
  simp only [rowFor, GridShape.jobAt_eqFor]

theorem stage_lengthFor (cfg : GridStep.Parameters) {m d : ℕ} (hd : d ≤ m) (W k : ℕ) (i : Fin 61) :
    (GridJobs.stageJobsFor hd cfg.width W k i).length =
      let n := stripHeight d W k / cfg.width i + 1
      n + OneTurnStage.padding n := by
  simp only [GridJobs.stageJobsFor, List.length_append, List.length_map, List.length_zipIdx,
    List.length_replicate, stripBlocks_length]

structure RegistersFor (cfg : GridStep.Parameters) (x : Data 35) (l : GridStep.Layout) (k : ℕ) (i : Fin 61) : Prop where
  blocks : x.regs blockCount = stripHeight l.active l.superWidth k / cfg.width i + 1
  limits : x.regs limit = x.regs blockCount + OneTurnStage.padding (x.regs blockCount)
  firstDepth : x.regs lo = stripStart l.active l.superWidth k
  rowCount : x.regs size = stripHeight l.active l.superWidth k
  blockWidth : x.regs width = cfg.width i
  common : GridHeaderWriter.Common (x.comap bank) l k
  const4 : x.regs (bank GridHeaderWriter.four) = 4
  const18 : x.regs (bank GridHeaderWriter.eighteen) = 18
  maskBase : x.regs (bank GridHeaderWriter.masks) = l.masks
  tempBase : x.regs (bank GridHeaderWriter.temp) = l.temp
  recordBase : x.regs (bank GridHeaderWriter.records) = l.records
  stageID : x.regs (bank GridHeaderWriter.stage) = i.val
  keyBits : x.regs (bank GridHeaderWriter.bits) = GridJobs.bitsFor l.side cfg.width i
  padTag : x.regs (bank GridHeaderWriter.padTurn) = GridStep.padTagFor cfg i

private theorem RegistersFor.frame {cfg : GridStep.Parameters} {x y : Data 35} {l : GridStep.Layout} {k : ℕ} {i : Fin 61}
    (hr : RegistersFor cfg x l k i)
    (h : ∀ j : Fin 35, (1 ≤ j.val ∧ j.val ≤ 12) ∨ (16 ≤ j.val ∧ j.val ≤ 17) ∨
      (25 ≤ j.val ∧ j.val ≤ 29) → y.regs j = x.regs j) : RegistersFor cfg y l k i := by
  have hbc := h blockCount (by decide)
  obtain ⟨a, b, c, d, e, f⟩ := hr.common
  refine ⟨hbc.trans hr.blocks, ?_, (h lo (by decide)).trans hr.firstDepth,
    (h size (by decide)).trans hr.rowCount, (h width (by decide)).trans hr.blockWidth, ?_,
    (h _ (by decide)).trans hr.const4, (h _ (by decide)).trans hr.const18,
    (h _ (by decide)).trans hr.maskBase, (h _ (by decide)).trans hr.tempBase,
    (h _ (by decide)).trans hr.recordBase, (h _ (by decide)).trans hr.stageID,
    (h _ (by decide)).trans hr.keyBits, (h _ (by decide)).trans hr.padTag⟩
  · rw [h limit (by decide), hbc, hr.limits]
  · exact ⟨(h _ (by decide)).trans a, (h _ (by decide)).trans b, (h _ (by decide)).trans c,
      (h _ (by decide)).trans d, (h _ (by decide)).trans e, (h _ (by decide)).trans f⟩

structure SpaceFor (cfg : GridStep.Parameters) (w : ℕ) (l : GridStep.Layout) (i : Fin 61) : Prop where
  dim : Fits w l.side
  input : Fits w (l.masks + l.side * l.side)
  scratch : Fits w (l.temp + l.side)
  sentinel : Fits w (2 ^ cfg.width i)
  dispatch : Fits w 244

private theorem block_execFor (cfg : GridStep.Parameters) {w out : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ)
    (i : Fin 61) (x : Data 35) (hr : RegistersFor cfg x l k i)
    (hbound : x.regs index < x.regs blockCount) (hout : x.regs dest = out)
    (hspace : Fits w (out + GridHeaders.registers.length)) (hs : SpaceFor cfg w l i) :
    ∃ y, ExecWithin w writeBlock x y (2 * GridHeaders.registers.length + 16) ∧
      RegistersFor cfg y l k i ∧ y.regs index = x.regs index ∧ y.regs dest = out + GridHeaders.registers.length ∧
      Block.HoldsList out (rowFor cfg l hd k i (x.regs index)) y.mem ∧
      ∀ a, a < out ∨ out + GridHeaders.registers.length ≤ a → y.mem a = x.mem a := by
  let j := x.regs index
  let h := stripHeight l.active l.superWidth k
  let s := stripStart l.active l.superWidth k
  let b := cfg.width i
  let c := j * b
  let r := h - c
  let f := s + c
  let n := min b r
  have hj : j < h / b + 1 := by simpa only [j, h, b, hr.blocks] using hbound
  let interval : SubstripInterval l.side := ⟨f, n, substrip_fit (stripHeight_fit hd) (Nat.le_of_lt_succ hj)⟩
  have hb : c ≤ h := (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hj)).trans (Nat.div_mul_le_self ..)
  have hh : h ≤ l.side := (Nat.sub_le ..).trans ((min_le_left ..).trans hd)
  have hf : f ≤ l.side := (Nat.le_add_right ..).trans interval.fit
  let t := (x.set consumed c).set first f |>.set remaining r |>.set frame j
  have ht : ExecWithin w coords x t 4 := by
    have hc := hs.dim.of_le (hb.trans hh)
    have hrFit : Fits w r := hs.dim.of_le ((Nat.sub_le h c).trans hh)
    have hfFit := hs.dim.of_le hf
    unfold coords
    ram_eval [t, j, b, c, f, r, s, h, hr.blockWidth, hr.firstDepth, hr.rowCount, hb, hc, hrFit, hfFit]
  have hw : t.regs width = b := by simpa +decide [t, b] using hr.blockWidth
  have hrem : t.regs remaining = r := by simp +decide [t]
  let z := t.set height n
  have hcl : ExecWithin w clamp t z 3 := by
    have hc : (Cond.lt width remaining).Holds t ↔ b < r := by simp [Cond.holds_lt, hw, hrem]
    by_cases h : b < r
    · have hcp : ExecWithin w (ram[height ← width] : Code .standard 35) t z 1 := by
        change ExecWithin w _ t (t.set height (min b r)) _
        rw [min_eq_left h.le, ← hw]
        exact ExecWithin.copy
      exact (ExecWithin.branch_pos (hc.mpr h) hcp).mono (by decide)
    · have hcp : ExecWithin w (ram[height ← remaining] : Code .standard 35) t z 1 := by
        change ExecWithin w _ t (t.set height (min b r)) _
        rw [min_eq_right (by omega : r ≤ b), ← hrem]
        exact ExecWithin.copy
      exact ExecWithin.branch_neg (mt hc.mp h) hcp
  have hzRegs (i' : Fin 35) (hi : (1 ≤ i'.val ∧ i'.val ≤ 12) ∨ (16 ≤ i'.val ∧ i'.val ≤ 17) ∨
      (25 ≤ i'.val ∧ i'.val ≤ 29)) : z.regs i' = x.regs i' := by
    have ne (a : Fin 35) (hh : a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 30 ∨ a.val = 31) :
        i' ≠ a := fun e => by have := congrArg Fin.val e; omega
    simp only [z, t, Data.set_regs_of_ne (ne consumed (by decide)), Data.set_regs_of_ne (ne first (by decide)),
      Data.set_regs_of_ne (ne remaining (by decide)), Data.set_regs_of_ne (ne frame (by decide)),
      Data.set_regs_of_ne (ne height (by decide))]
  have hzr := hr.frame hzRegs
  have hr' : GridHeaderWriter.BlockRegistersFor cfg (z.comap bank) l i k interval j :=
    ⟨hzr.common, hzr.const4, hzr.maskBase, hzr.tempBase, hzr.recordBase, hzr.stageID,
      by change z.regs first = f; simp +decide [z, t],
      by change z.regs height = n; simp [z],
      by change z.regs frame = j; simp +decide [z, t], hzr.keyBits⟩
  have hzOut : z.regs dest = out := by simpa +decide [z, t] using hout
  have hsFit : Fits w (l.masks + interval.first * l.side) :=
    hs.input.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hf) _)
  have hn : n ≤ b := min_le_left ..
  have hp := hs.sentinel.of_le (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨y, hy, ⟨hyHold, hyDest, hyFrame, hyReg⟩, hlarge⟩ := ExecWithin.rename_post bank_inj
    (GridHeaderWriter.block_execFor cfg l i k interval j (z.comap bank) hr' hzOut hspace hsFit hs.scratch hp hs.dispatch)
  have hi' : y.regs index = x.regs index :=
    (hlarge index (outside_bank _ (by decide))).trans (by simp +decide [z, t])
  have hrow : rowFor cfg l hd k i j = (GridHeaders.fieldsFor cfg l ⟨k, i, .block interval j⟩).map Prod.snd := by
    simp only [rowFor, GridShape.jobAtFor, dite_eq_left (show j < stripHeight l.active l.superWidth k /
      cfg.width i + 1 from hj), Option.elim_some]
    rfl
  exact ⟨y, ht.seq (hcl.seq hy), hzr.frame (frame_call hyReg hlarge), hi', hyDest, hrow ▸ hyHold,
    fun a ha => hyFrame a ha⟩

private theorem written_eqFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ) (i : Fin 61)
    (n : ℕ) (hn : n ≤ (GridJobs.stageJobsFor hd cfg.width l.superWidth k i).length) :
    (List.range n).flatMap (rowFor cfg l hd k i) =
      ((GridJobs.stageJobsFor hd cfg.width l.superWidth k i).take n).flatMap
        (fun job => (GridHeaders.fieldsFor cfg l job).map Prod.snd) := by
  simp only [List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, min_eq_left hn]
  · intro j hj hj'
    have hl : j < (GridJobs.stageJobsFor hd cfg.width l.superWidth k i).length := by
      exact (show j < n by simpa only [List.length_map, List.length_range] using hj).trans_le hn
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_take, row_eqFor,
      List.getElem?_eq_getElem hl]
    rfl

private theorem field_countFor (cfg : GridStep.Parameters) (l : GridStep.Layout) (job : GridJobs.Job l.side) :
    ((GridHeaders.fieldsFor cfg l job).map Prod.snd).length = GridHeaders.registers.length := by
  rw [List.length_map, ← GridHeaders.fieldsFor_registers cfg l job, List.length_map]

/-- Write every normal and padding header for one strip and stage. -/
theorem execFor (cfg : GridStep.Parameters) {w out : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ)
    (i : Fin 61) (x : Data 35) (hr : RegistersFor cfg x l k i) (hi : x.regs index = 0) (hOut : x.regs dest = out)
    (hs : SpaceFor cfg w l i)
    (hSpace : Fits w (out + (GridJobs.stageJobsFor hd cfg.width l.superWidth k i).length * GridHeaders.registers.length)) :
    let jobs := GridJobs.stageJobsFor hd cfg.width l.superWidth k i
    let fields := fun job => (GridHeaders.fieldsFor cfg l job).map Prod.snd
    let s := GridHeaders.registers.length
    ∃ y, ExecWithin w code x y ((2 * s + 21) * jobs.length + 2) ∧ y.regs dest = out + jobs.length * s ∧
      Block.HoldsList out (jobs.flatMap fields) y.mem ∧
      (∀ a, a < out ∨ out + jobs.length * s ≤ a → y.mem a = x.mem a) ∧ RegistersFor cfg y l k i := by
  intro jobs fields s
  let n := jobs.length
  let wordsAt := rowFor cfg l hd k i
  have hlimit (y : Data 35) (hy : RegistersFor cfg y l k i) : y.regs limit = n := by
    rw [hy.limits, hy.blocks]
    exact (stage_lengthFor cfg hd l.superWidth k i).symm
  have hpre (j : ℕ) (hj : j ≤ n) : ((List.range j).flatMap wordsAt).length = j * s := by
    rw [written_eqFor cfg l hd k i j hj, RAMDescriptorWriter.records_length _ _ (field_countFor cfg l),
      List.length_take, min_eq_left hj]
  have hstep (y : Data 35) (hy : RegistersFor cfg y l k i) (hj : y.regs index < n)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap wordsAt).length) :
      let j := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w step y z (2 * s + 19) ∧ RegistersFor cfg z l k i ∧ z.regs index = j + 1 ∧
        z.regs dest = p + (wordsAt j).length ∧ Block.HoldsList p (wordsAt j) z.mem ∧
        ∀ a, a < p ∨ p + (wordsAt j).length ≤ a → z.mem a = y.mem a := by
    let j := y.regs index
    let p := y.regs dest
    have hpd : p = out + j * s := hp.trans (congrArg (out + ·) (hpre j hj.le))
    have hfit : Fits w (p + s) := hSpace.of_le (by
      rw [hpd, Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right s hj) _)
    have hlo : (Cond.lt index blockCount).Holds y ↔ j < y.regs blockCount := Cond.holds_lt
    have hrow : (wordsAt j).length = s := by
      have hj' : j < jobs.length := hj
      change (rowFor cfg l hd k i j).length = s
      rw [row_eqFor, List.getElem?_eq_getElem hj']
      exact field_countFor cfg l _
    let action : Code .standard 35 := .branch (.lt index blockCount) writeBlock (GridHeaderWriter.padCode.rename bank)
    have hcall : ∃ z, ExecWithin w action y z (2 * s + 18) ∧ RegistersFor cfg z l k i ∧
        z.regs index = j ∧ z.regs dest = p + s ∧ Block.HoldsList p (wordsAt j) z.mem ∧
        ∀ a, a < p ∨ p + s ≤ a → z.mem a = y.mem a := by
      by_cases hb : j < y.regs blockCount
      · obtain ⟨z, hz, hzr, hidx, hdest, hh, hf⟩ := block_execFor cfg l hd k i y hy hb rfl hfit hs
        exact ⟨z, (ExecWithin.branch_pos (hlo.mpr hb) hz).mono (by omega), hzr, hidx, hdest, hh, hf⟩
      · obtain ⟨z, hz, ⟨hh, hdest, hf, hregs⟩, hlarge⟩ := ExecWithin.rename_post bank_inj
          (GridHeaderWriter.pad_execFor cfg l i k (y.comap bank) hy.common rfl hy.const18 hy.padTag hfit hs.dispatch)
        have hn : ¬j < stripHeight l.active l.superWidth k / cfg.width i + 1 := by
          simpa only [hy.blocks] using hb
        have hj' : j < (stripHeight l.active l.superWidth k / cfg.width i + 1) +
            OneTurnStage.padding (stripHeight l.active l.superWidth k / cfg.width i + 1) := by
          simpa only [n, jobs, stage_lengthFor] using hj
        have he : wordsAt j = (GridHeaders.fieldsFor cfg l ⟨k, i, .pad⟩).map Prod.snd := by
          simp only [wordsAt, rowFor, GridShape.jobAtFor, dite_eq_right hn, ite_eq_left hj', Option.elim_some]
        exact ⟨z, (ExecWithin.branch_neg (mt hlo.mp hb) hz).mono (by omega), hy.frame (frame_call hregs hlarge),
          hlarge _ (outside_bank _ (by decide)), hdest, he ▸ hh, hf⟩
    obtain ⟨z, hz, hzr, hzi, hzd, hmem, hframe⟩ := hcall
    have h1 := hzr.common.const1
    change z.regs one = 1 at h1
    have hpos : 0 < s := GridHeaders.registers_pos
    have hjFit : Fits w (j + 1) := hSpace.of_le
      (hj.trans_le ((Nat.le_mul_of_pos_right n hpos).trans (Nat.le_add_left ..)))
    let zz := z.set index (j + 1)
    have hzz : ExecWithin w (ram[index ← index + one] : Code .standard 35) z zz 1 := by
      ram_eval [zz, hzi, h1, hjFit]
    have hzregs : RegistersFor cfg zz l k i := hzr.frame (fun r hr => by
      apply Data.set_regs_of_ne
      intro he
      subst r
      simp at hr)
    refine ⟨zz, hz.seq hzz, hzregs, Data.set_regs_self .., ?_, hmem, ?_⟩
    · change zz.regs dest = p + (wordsAt j).length
      rw [hrow, show zz.regs dest = z.regs dest from Data.set_regs_of_ne (by decide) _]
      exact hzd
    · change ∀ a, a < p ∨ p + (wordsAt j).length ≤ a → zz.mem a = y.mem a
      simpa only [hrow, show zz.mem = z.mem from rfl] using hframe
  obtain ⟨y, hy, hyRegs, hdest, hmem, hframe⟩ :=
    RAMDescriptorWriter.stream_exec index limit dest step wordsAt (fun y => RegistersFor cfg y l k i) x hr hi hOut hlimit hstep
  have hw : (List.range n).flatMap wordsAt = jobs.flatMap fields := by
    rw [written_eqFor cfg l hd k i n le_rfl, List.take_of_length_le le_rfl]
  rw [hpre n le_rfl] at hdest hframe
  rw [hw] at hmem
  exact ⟨y, by simpa only [code, show 2 * s + 19 + 2 = 2 * s + 21 by omega] using hy, hdest, hmem, hframe, hyRegs⟩

/-- Write every normal and padding header for one strip and stage. -/
theorem exec {w out : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side) (k : ℕ)
    (i : Fin 61) (x : Data 35) (hr : Registers x l k i) (hi : x.regs index = 0) (hOut : x.regs dest = out)
    (hs : Space w l i)
    (hSpace : Fits w (out + (GridJobs.stageJobs hd l.unit l.superWidth k i).length * GridHeaders.registers.length)) :
    let jobs := GridJobs.stageJobs hd l.unit l.superWidth k i
    let fields := fun job => (GridHeaders.fields l job).map Prod.snd
    let s := GridHeaders.registers.length
    ∃ y, ExecWithin w code x y ((2 * s + 21) * jobs.length + 2) ∧ y.regs dest = out + jobs.length * s ∧
      Block.HoldsList out (jobs.flatMap fields) y.mem ∧
      (∀ a, a < out ∨ out + jobs.length * s ≤ a → y.mem a = x.mem a) ∧ Registers y l k i := by
  let cfg := GridStep.standardParameters l.unit
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := hr
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := hs
  obtain ⟨y, hy, hOut', hMem, hFrame, hr'⟩ := execFor cfg l hd k i x
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ hi hOut
    ⟨s₁, s₂, s₃, s₄, s₅⟩ hSpace
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄⟩ := hr'
  exact ⟨y, hy, hOut', hMem, hFrame, ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄⟩⟩

end Rubik.Cube.Slotnet61.GridStageHeaders
