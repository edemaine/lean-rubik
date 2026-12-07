module

public import Rubik.Slotnet61GridJobs
public import Rubik.Slotnet61PaddingRAM
public import Rubik.RAMDispatch
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Load one emission descriptor and dispatch to its physical turn code. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridStep

open Cslib.WordRAM GridJobs RunEmission
open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits)

def bank (i : Fin 95) : Fin 100 := Fin.castLE (by decide) i
def cursor : Fin 100 := 95
def limit : Fin 100 := 96
def one : Fin 100 := 97
def tag : Fin 100 := 98
def scratch : Fin 100 := 99

abbrev output : Fin 100 := bank (SubstripRAM.movesBank rowDest)

/-- Padding uses a separate set of temporary registers and shares only the
output cursor with the block routines. -/
def padBank (i : Fin 10) : Fin 100 :=
  if i = PaddingRAM.dest then output else Fin.castLE (by decide) i

private theorem bank_inj : Function.Injective bank := Fin.castLE_injective (by decide)

private theorem pad_inj : Function.Injective padBank := by
  intro i j he
  simp only [padBank] at he
  split at he <;> split at he
  · rename_i hi hj
    exact hi.trans hj.symm
  · have h := congrArg Fin.val he
    change output.val = j.val at h
    have hj := j.isLt
    have ho : 43 ≤ output.val := by decide
    omega
  · have h := congrArg Fin.val he
    change i.val = output.val at h
    have hi := i.isLt
    have ho : 43 ≤ output.val := by decide
    omega
  · exact Fin.castLE_injective (by decide : 10 ≤ 100) he

def blockID (i : Fin 61) (frame : ℕ) : Fin 244 :=
  ⟨i.val * 4 + frame % 4, by
    have hi := i.isLt
    have hf := Nat.mod_lt frame (by decide : 0 < 4)
    omega⟩

def idStage (i : Fin 244) : Fin 61 :=
  ⟨i.val / 4, (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr i.isLt⟩

def blockRoutine (i : Fin 244) : Code .standard 100 :=
  (SubstripRAM.code (SlotnetColumnFrame.framedStage (stageAt (idStage i)) (i.val % 4))).rename bank

def routines : List (Code .standard 100) :=
  (List.ofFn blockRoutine) ++ [PaddingRAM.code.rename padBank]

def code : Code .standard 100 := RAMDispatch.code tag scratch 0 routines

theorem blockID_stage (i : Fin 61) (n : ℕ) : idStage (blockID i n) = i := by
  apply Fin.ext
  change (i.val * 4 + n % 4) / 4 = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 4),
    Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 4)), Nat.zero_add]

theorem blockID_frame (i : Fin 61) (n : ℕ) : (blockID i n).val % 4 = n % 4 := by
  change (i.val * 4 + n % 4) % 4 = n % 4
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]

@[simp] theorem routines_length : routines.length = 245 := by
  simp only [routines, List.length_append, List.length_ofFn, List.length_singleton]

def blockDispatch (i : Fin 61) (frame : ℕ) : Fin routines.length :=
  ⟨(blockID i frame).val, by rw [routines_length]; exact (blockID i frame).isLt.trans (by decide)⟩

theorem blockRoutine_at (i : Fin 61) (frame : ℕ) :
    routines.get (blockDispatch i frame) =
      (SubstripRAM.code (SlotnetColumnFrame.framedStage (stageAt i) frame)).rename bank := by
  have hi : (blockID i frame).val < (List.ofFn blockRoutine).length := by
    rw [List.length_ofFn]
    exact (blockID i frame).isLt
  have hb : (blockID i frame).val < ((List.ofFn blockRoutine) ++ [PaddingRAM.code.rename padBank]).length := by
    rw [List.length_append]
    exact hi.trans_le (Nat.le_add_right ..)
  change ((List.ofFn blockRoutine) ++ [PaddingRAM.code.rename padBank])[(blockID i frame).val]'hb = _
  rw [List.getElem_append_left hi, List.getElem_ofFn]
  change blockRoutine (blockID i frame) = _
  simp only [blockRoutine, blockID_stage, blockID_frame, SlotnetColumnFrame.framedStage,
    SlotnetColumnFrame.adjustment, SlotnetColumnFrame.framePower, Nat.mod_mod]

structure Layout where
  side : ℕ
  active : ℕ
  superWidth : ℕ
  unit : ℕ
  masks : ℕ
  temp : ℕ
  records : ℕ

abbrev sortReg (r : Fin 28) := bank (SubstripRAM.recordBank (BlockRecords.sortBank r))
abbrev filterReg (r : Fin 15) := bank (SubstripRAM.recordBank (BlockRecords.filterBank r))
abbrev rowReg (r : Fin 18) := bank (SubstripRAM.movesBank (rowBank r))
abbrev runReg (r : Fin 34) := bank (SubstripRAM.movesBank (runBank r))

def blockFields (l : Layout) (i : Fin 61) (k first h frame : ℕ) : List (Fin 100 × ℕ) :=
  let start := l.masks + first * l.side
  let sentinel := 2 ^ h
  [(tag, (blockID i frame).val),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.column), 0),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.input), start),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.output), l.temp),
    (sortReg (StripRecordsRAM.Sorted.prepareBank (StripRecordsRAM.bank StripMaskRAM.limit)), h),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.columns), l.side),
    (sortReg (StripRecordsRAM.Sorted.prepareBank (StripRecordsRAM.bank StripMaskRAM.stage)), i.val),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.constOne), 1),
    (sortReg (StripRecordsRAM.Sorted.sortBank len), l.side),
    (sortReg (StripRecordsRAM.Sorted.sortBank src), l.temp),
    (sortReg (StripRecordsRAM.Sorted.sortBank dst), l.temp + l.side),
    (sortReg (StripRecordsRAM.Sorted.sortBank bits), GridJobs.bits l.side l.unit i),
    (filterReg StripOutsideColumnsRAM.cursor, 0), (filterReg StripOutsideColumnsRAM.dest, l.records),
    (filterReg StripOutsideColumnsRAM.endAddr, l.records), (filterReg StripOutsideColumnsRAM.limit, l.side),
    (filterReg StripOutsideColumnsRAM.side, l.side), (filterReg StripOutsideColumnsRAM.active, l.active),
    (filterReg StripOutsideColumnsRAM.width, l.superWidth), (filterReg StripOutsideColumnsRAM.strip, k),
    (filterReg StripOutsideColumnsRAM.one, 1), (rowReg RunTurnsRAM.height, h), (rowReg RunTurnsRAM.firstRow, first),
    (rowReg RunTurnsRAM.mask, sentinel - 1), (rowReg RunTurnsRAM.cols, l.side),
    (rowReg RunTurnsRAM.input, l.records), (rowReg RunTurnsRAM.count, 0), (runReg StripTurnsRAM.cursor, 0),
    (runReg StripTurnsRAM.height, h), (runReg StripTurnsRAM.firstRow, first), (runReg StripTurnsRAM.cols, l.side),
    (runReg StripTurnsRAM.source, l.records), (runReg StripTurnsRAM.limit, 0), (runReg StripTurnsRAM.sentinel, sentinel)]

def blockWord (l : Layout) (i : Fin 61) (k frame : ℕ) (b : SubstripInterval l.side)
    (mem : ℕ → ℕ) : List (Move l.side) :=
  blockMoves (rowInterval b.fit) (SlotnetColumnFrame.framedStage (stageAt i) frame)
    (SubstripRAM.sortedKeys (m := l.side) (h := b.height) l.active l.superWidth k
      (l.masks + b.first * l.side) i.val mem)

structure BlockSpace (l : Layout) (w : ℕ) (i : Fin 61) (b : SubstripInterval l.side) (out frame : ℕ) : Prop where
  rowsFit : Fits w (l.masks + (b.first + b.height + 1) * l.side)
  masksBelow : l.masks + (b.first + b.height) * l.side ≤ l.temp
  recordsBelow : l.temp + 2 * l.side ≤ l.records
  outputBelow : l.records + l.side ≤ out
  outputFits : Fits w (out + SubstripRAM.room l.side b.height (SlotnetColumnFrame.framedStage (stageAt i) frame))
  rowFits : Fits w (18 * (b.first + b.height + 1))
  columnFits : Fits w (18 * (l.side + 1))
  keyFits : Fits w (2 ^ b.height * l.side)
  keyBits : 2 ^ b.height * l.side ≤ 2 ^ GridJobs.bits l.side l.unit i
  bitsFit : Fits w (GridJobs.bits l.side l.unit i)
  dispatchFit : Fits w 245

def padDispatch : Fin routines.length := ⟨244, by rw [routines_length]; decide⟩

theorem padRoutine_at : routines.get padDispatch = PaddingRAM.code.rename padBank := by
  have h : (List.ofFn blockRoutine).length = 244 := List.length_ofFn
  have hb : 244 < ((List.ofFn blockRoutine) ++ [PaddingRAM.code.rename padBank]).length := by
    rw [List.length_append, h, List.length_singleton]
    decide
  change ((List.ofFn blockRoutine) ++ [PaddingRAM.code.rename padBank])[244]'hb = _
  rw [List.getElem_append_right h.le]
  simp only [h, Nat.sub_self, List.getElem_cons_zero]

def padTag (i : Fin 61) : ℕ :=
  let c := (stageAt i).column
  ColumnTurnsRAM.turnTag c.1 c.2.1.2 c.2.2

def padFields (l : Layout) (i : Fin 61) (k : ℕ) : List (Fin 100 × ℕ) :=
  [(tag, padDispatch.val), (padBank PaddingRAM.cursor, 0), (padBank PaddingRAM.limit, l.active),
    (padBank PaddingRAM.width, l.superWidth), (padBank PaddingRAM.strip, k),
    (padBank PaddingRAM.tag, padTag i), (padBank PaddingRAM.one, 1), (padBank PaddingRAM.stride, 18)]

def padWord (l : Layout) (i : Fin 61) (k : ℕ) : List (Move l.side) :=
  (BlockRecords.outside l.side l.active l.superWidth k).map fun c => (stageAt i).columnAt c.succ

private theorem outside_values (m : ℕ) {d : ℕ} (hd : d ≤ m) (W k : ℕ) :
    (BlockRecords.outside m d W k).map Fin.val = (List.range d).filter (fun j => decide (j / W ≠ k)) := by
  let keep := fun j : ℕ => decide (j < d ∧ j / W ≠ k)
  have he : (List.finRange m).map Fin.val = List.range m := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
  change ((List.finRange m).filter (keep ∘ Fin.val)).map Fin.val = _
  rw [← List.filter_map, he]
  have h (xs : List ℕ) : (xs.filter keep).Pairwise (· ≤ ·) → (xs.filter keep).Nodup →
      (∀ j, j ∈ xs ↔ j < m) → xs.filter keep = (List.range d).filter (fun j => decide (j / W ≠ k)) := by
    intro hsorted hnd hmem
    apply List.Perm.eq_of_pairwise' hsorted (List.pairwise_le_range.filter _)
    apply (List.perm_ext_iff_of_nodup hnd (List.nodup_range.filter _)).mpr
    intro j
    simp only [List.mem_filter, hmem, keep, decide_eq_true_eq, List.mem_range]
    omega
  exact h _ (List.pairwise_le_range.filter _) (List.nodup_range.filter _) (fun _ => List.mem_range)

theorem padWord_encoded (l : Layout) (i : Fin 61) (k : ℕ) (hd : l.active ≤ l.side) :
    (padWord l i k).map ColumnTurnsRAM.encodeMove = PaddingRAM.words l.active l.superWidth k (padTag i) := by
  simp only [padWord, List.map_map, Function.comp_def, PaddingRAM.words, ← outside_values l.side hd, padTag,
    OneTurnStage.columnAt, ColumnTurnsRAM.encodeMove, Fin.val_succ]

/-- Stage words and radix widths for a fixed emission schedule. -/
structure Parameters where
  stage : Fin 61 → OneTurnStage
  width : Fin 61 → ℕ
  baseline : ∀ i frame, (SlotnetColumnFrame.framedStage (stage i) frame).baseline.length ≤ 202
  runTemplate : ∀ i frame, (RunEmission.runTemplate
    (SlotnetColumnFrame.framedStage (stage i) frame)).length ≤ 105

def blockRoutineFor (p : Parameters) (i : Fin 244) : Code .standard 100 :=
  (SubstripRAM.code (SlotnetColumnFrame.framedStage (p.stage (idStage i)) (i.val % 4))).rename bank

def routinesFor (p : Parameters) : List (Code .standard 100) :=
  (List.ofFn (blockRoutineFor p)) ++ [PaddingRAM.code.rename padBank]

def codeFor (p : Parameters) : Code .standard 100 := RAMDispatch.code tag scratch 0 (routinesFor p)

@[simp] theorem routines_lengthFor (p : Parameters) : (routinesFor p).length = 245 := by
  simp only [routinesFor, List.length_append, List.length_ofFn, List.length_singleton]

def blockDispatchFor (p : Parameters) (i : Fin 61) (frame : ℕ) : Fin (routinesFor p).length :=
  ⟨(blockID i frame).val, by rw [routines_lengthFor]; exact (blockID i frame).isLt.trans (by decide)⟩

theorem blockRoutine_atFor (p : Parameters) (i : Fin 61) (frame : ℕ) :
    (routinesFor p).get (blockDispatchFor p i frame) =
      (SubstripRAM.code (SlotnetColumnFrame.framedStage (p.stage i) frame)).rename bank := by
  have hi : (blockID i frame).val < (List.ofFn (blockRoutineFor p)).length := by
    rw [List.length_ofFn]
    exact (blockID i frame).isLt
  have hb : (blockID i frame).val < ((List.ofFn (blockRoutineFor p)) ++ [PaddingRAM.code.rename padBank]).length := by
    rw [List.length_append]
    exact hi.trans_le (Nat.le_add_right ..)
  change ((List.ofFn (blockRoutineFor p)) ++ [PaddingRAM.code.rename padBank])[(blockID i frame).val]'hb = _
  rw [List.getElem_append_left hi, List.getElem_ofFn]
  change blockRoutineFor p (blockID i frame) = _
  simp only [blockRoutineFor, blockID_stage, blockID_frame, SlotnetColumnFrame.framedStage,
    SlotnetColumnFrame.adjustment, SlotnetColumnFrame.framePower, Nat.mod_mod]

def blockFieldsFor (p : Parameters) (l : Layout) (i : Fin 61) (k first h frame : ℕ) : List (Fin 100 × ℕ) :=
  let start := l.masks + first * l.side
  let sentinel := 2 ^ h
  [(tag, (blockID i frame).val),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.column), 0),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.input), start),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.output), l.temp),
    (sortReg (StripRecordsRAM.Sorted.prepareBank (StripRecordsRAM.bank StripMaskRAM.limit)), h),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.columns), l.side),
    (sortReg (StripRecordsRAM.Sorted.prepareBank (StripRecordsRAM.bank StripMaskRAM.stage)), i.val),
    (sortReg (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.constOne), 1),
    (sortReg (StripRecordsRAM.Sorted.sortBank len), l.side),
    (sortReg (StripRecordsRAM.Sorted.sortBank src), l.temp),
    (sortReg (StripRecordsRAM.Sorted.sortBank dst), l.temp + l.side),
    (sortReg (StripRecordsRAM.Sorted.sortBank bits), GridJobs.bitsFor l.side p.width i),
    (filterReg StripOutsideColumnsRAM.cursor, 0), (filterReg StripOutsideColumnsRAM.dest, l.records),
    (filterReg StripOutsideColumnsRAM.endAddr, l.records), (filterReg StripOutsideColumnsRAM.limit, l.side),
    (filterReg StripOutsideColumnsRAM.side, l.side), (filterReg StripOutsideColumnsRAM.active, l.active),
    (filterReg StripOutsideColumnsRAM.width, l.superWidth), (filterReg StripOutsideColumnsRAM.strip, k),
    (filterReg StripOutsideColumnsRAM.one, 1), (rowReg RunTurnsRAM.height, h), (rowReg RunTurnsRAM.firstRow, first),
    (rowReg RunTurnsRAM.mask, sentinel - 1), (rowReg RunTurnsRAM.cols, l.side),
    (rowReg RunTurnsRAM.input, l.records), (rowReg RunTurnsRAM.count, 0), (runReg StripTurnsRAM.cursor, 0),
    (runReg StripTurnsRAM.height, h), (runReg StripTurnsRAM.firstRow, first), (runReg StripTurnsRAM.cols, l.side),
    (runReg StripTurnsRAM.source, l.records), (runReg StripTurnsRAM.limit, 0), (runReg StripTurnsRAM.sentinel, sentinel)]

def blockWordFor (p : Parameters) (l : Layout) (i : Fin 61) (k frame : ℕ) (b : SubstripInterval l.side)
    (mem : ℕ → ℕ) : List (Move l.side) :=
  blockMoves (rowInterval b.fit) (SlotnetColumnFrame.framedStage (p.stage i) frame)
    (SubstripRAM.sortedKeys (m := l.side) (h := b.height) l.active l.superWidth k
      (l.masks + b.first * l.side) i.val mem)

structure BlockSpaceFor (p : Parameters) (l : Layout) (w : ℕ) (i : Fin 61) (b : SubstripInterval l.side) (out frame : ℕ) : Prop where
  rowsFit : Fits w (l.masks + (b.first + b.height + 1) * l.side)
  masksBelow : l.masks + (b.first + b.height) * l.side ≤ l.temp
  recordsBelow : l.temp + 2 * l.side ≤ l.records
  outputBelow : l.records + l.side ≤ out
  outputFits : Fits w (out + SubstripRAM.room l.side b.height (SlotnetColumnFrame.framedStage (p.stage i) frame))
  rowFits : Fits w (18 * (b.first + b.height + 1))
  columnFits : Fits w (18 * (l.side + 1))
  keyFits : Fits w (2 ^ b.height * l.side)
  keyBits : 2 ^ b.height * l.side ≤ 2 ^ GridJobs.bitsFor l.side p.width i
  bitsFit : Fits w (GridJobs.bitsFor l.side p.width i)
  dispatchFit : Fits w 245

set_option maxHeartbeats 1300000 in
set_option maxHeartbeats 1300000 in
theorem exec_blockFor (p : Parameters) {w : ℕ} (l : Layout) (i : Fin 61) (k frame : ℕ) (b : SubstripInterval l.side)
    (x : Data 100) (hm : 0 < l.side) (hspace : BlockSpaceFor p l w i b (x.regs output) frame)
    (hvalues : ∀ field ∈ blockFieldsFor p l i k b.first b.height frame, x.regs field.1 = field.2)
    (hdata : ∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) :
    let out := x.regs output
    let word := blockWordFor p l i k frame b x.mem
    ∃ y, ExecWithin w (codeFor p) x y (SubstripRAM.cost l.side b.height (GridJobs.bitsFor l.side p.width i) + 735) ∧
      Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧
      word.length ≤ SubstripRAM.room l.side b.height (SlotnetColumnFrame.framedStage (p.stage i) frame) ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      ∀ a, (a < l.temp ∨ l.records + l.side ≤ a) →
        (a < out ∨ out + word.length ≤ a) → y.mem a = x.mem a := by
  let t := SlotnetColumnFrame.framedStage (p.stage i) frame
  let out := x.regs output
  let word := blockWordFor p l i k frame b x.mem
  let s := l.masks + b.first * l.side
  let h := b.height
  let keys := GridJobs.bitsFor l.side p.width i
  let sentinel := 2 ^ h
  let result (y : Data 100) :=
    Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧
    word.length ≤ SubstripRAM.room l.side b.height t ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
    ∀ a, (a < l.temp ∨ l.records + l.side ≤ a) →
      (a < out ∨ out + word.length ≤ a) → y.mem a = x.mem a
  have htag : x.regs tag = 0 + (blockDispatchFor p i frame).val := by
    simpa only [Nat.zero_add, blockDispatchFor] using hvalues _ List.mem_cons_self
  have hcase (a : Data 100) (ham : a.mem = x.mem) (har : ∀ j ≠ scratch, a.regs j = x.regs j) :
      ∃ y, ExecWithin w ((routinesFor p).get (blockDispatchFor p i frame)) a y (SubstripRAM.cost l.side h keys) ∧ result y := by
    let fs := blockFieldsFor p l i k b.first h frame
    have f (j : Fin 34) : a.regs fs[j.val].1 = fs[j.val].2 :=
      (har _ (by
        intro he
        have hc := congrArg Fin.val he
        have hp : ∀ field ∈ fs.map Prod.fst, field.val ≤ 98 := by
          change ∀ field ∈ (blockFields ⟨0,0,0,0,0,0,0⟩ 0 0 0 0 0).map Prod.fst, field.val ≤ 98
          decide
        have hh := hp _ (List.mem_map_of_mem (List.getElem_mem (by exact j.isLt)))
        change fs[j.val].1.val = 99 at hc
        omega)).trans (hvalues _ (List.getElem_mem (by exact j.isLt)))
    let z := a.comap bank
    have hs : BlockRecords.SortRegisters (z.comap SubstripRAM.recordBank) h l.side s l.temp i.val keys :=
      ⟨f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11⟩
    have hf : BlockRecords.FilterRegisters (z.comap SubstripRAM.recordBank) l.side l.active l.superWidth k l.records :=
      ⟨f 12, f 13, f 14, f 15, f 16, f 17, f 18, f 19, f 20⟩
    have hr : RunTurnsRAM.Registers (rowLayout h b.first (sentinel - 1) l.side l.records)
        ((z.comap SubstripRAM.movesBank).comap rowBank) := ⟨f 21, f 22, f 23, f 24, f 25, f 26⟩
    have hrun : StripTurnsRAM.Registers (SubstripRAM.stripLayout h b.first l.side l.records sentinel 0)
        ((z.comap SubstripRAM.movesBank).comap runBank) := ⟨f 28, f 29, f 30, f 31, f 32, f 33⟩
    have hcursor : ((z.comap SubstripRAM.movesBank).comap runBank).regs StripTurnsRAM.cursor = 0 := f 27
    have hdest : (z.comap SubstripRAM.movesBank).regs rowDest = out := har output (by decide)
    have hsen : Fits w sentinel := hspace.keyFits.of_le (Nat.le_mul_of_pos_right _ hm)
    have hmFit : Fits w (sentinel - 1) := hsen.of_le (Nat.sub_le ..)
    have hbits (j : ℕ) (hj : j < h) : (sentinel - 1).testBit j = true := by
      simp only [sentinel, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
    have hfit : StripTurnsRAM.FitsLayout w (SubstripRAM.stripLayout h b.first l.side l.records sentinel l.side) :=
      ⟨hm, hspace.outputFits.of_le (hspace.outputBelow.trans (Nat.le_add_right ..)), hspace.rowFits,
        hspace.columnFits, hsen⟩
    have htab (addr : ℕ) (h₀ : s ≤ addr) (h₁ : addr < s + h * l.side) : Fits w (z.mem addr) := by
      change Fits w (a.mem addr)
      rw [ham]
      apply hdata addr ((Nat.le_add_right ..).trans h₀)
      apply h₁.trans_le
      change l.masks + b.first * l.side + b.height * l.side ≤ _
      rw [Nat.add_assoc, ← Nat.add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ b.fit) _
    have hsep : s + h * l.side ≤ l.temp := by simpa only [s, ← Nat.add_assoc, Nat.add_mul] using hspace.masksBelow
    have hsFit : Fits w (s + (h + 1) * l.side) := by
      convert hspace.rowsFit using 1
      dsimp [s, h]; ring
    have hcall : ∃ v, ExecWithin w (SubstripRAM.code t) z v (SubstripRAM.cost l.side h keys) ∧
        Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) v.mem ∧
        (v.comap SubstripRAM.movesBank).regs rowDest = out + word.length ∧
        word.length ≤ SubstripRAM.room l.side b.height t ∧
        ∀ addr, (addr < l.temp ∨ l.records + l.side ≤ addr) →
          (addr < out ∨ out + word.length ≤ addr) → v.mem addr = x.mem addr := by
      obtain ⟨v, sorted, hv, hperm, hsorted, hvw, hvo, hvlen, hvf⟩ :=
        SubstripRAM.exec z (rowInterval b.fit) t hm (fun _ => rfl) hs hf hr hdest hmFit hbits hrun hcursor hfit
          hsep hspace.recordsBelow hspace.outputBelow hsFit hspace.outputFits hspace.keyFits hspace.keyBits
          hspace.bitsFit le_rfl htab
      have hlen : sorted.length ≤ l.side := hperm.length_eq.le.trans (by
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans_eq List.length_finRange)
      have hcost := SubstripRAM.native_cost_le_for t
        (SubstripRAM.stripLayout h b.first l.side l.records sentinel sorted.length) sorted keys hlen
        (p.baseline i frame) (p.runTemplate i frame)
      have he := SubstripRAM.keys_eq sorted hperm hsorted
      change sorted = SubstripRAM.sortedKeys _ _ _ _ _ a.mem at he
      rw [ham] at he
      have hword : blockMoves (rowInterval b.fit) t sorted = word := by rw [he]; rfl
      refine ⟨v, hv.mono hcost, hword ▸ hvw, hword ▸ hvo, hword ▸ hvlen, ?_⟩
      intro addr hw ho
      exact (hvf addr hw (by rw [hword]; exact ho)).trans (congrFun ham addr)
    obtain ⟨y, hy, ⟨hyw, hyo, hyLen, hyf⟩, hfr⟩ := ExecWithin.rename_post bank_inj hcall
    have hregs (r : Fin 100) (hr : 95 ≤ r.val) (hne : r ≠ scratch) : y.regs r = x.regs r := by
      apply Eq.trans (hfr r ?_) (har r hne)
      intro j hj
      have hh := congrArg Fin.val hj
      have hj' := j.isLt
      change j.val = r.val at hh
      omega
    rw [blockRoutine_atFor]
    exact ⟨y, hy, hyw, hyo, hyLen, hregs _ (by decide) (by decide),
      hregs _ (by decide) (by decide), hregs _ (by decide) (by decide), hyf⟩
  obtain ⟨y, hy, hQ⟩ := RAMDispatch.exec tag scratch (by decide) 0 (routinesFor p) (blockDispatchFor p i frame) x
    htag (by simpa using hspace.dispatchFit) result hcase
  exact ⟨y, by simpa [codeFor, Nat.add_comm] using hy, hQ⟩

def padDispatchFor (p : Parameters) : Fin (routinesFor p).length := ⟨244, by rw [routines_lengthFor]; decide⟩

theorem padRoutine_atFor (p : Parameters) : (routinesFor p).get (padDispatchFor p) = PaddingRAM.code.rename padBank := by
  have h : (List.ofFn (blockRoutineFor p)).length = 244 := List.length_ofFn
  have hb : 244 < ((List.ofFn (blockRoutineFor p)) ++ [PaddingRAM.code.rename padBank]).length := by
    rw [List.length_append, h, List.length_singleton]
    decide
  change ((List.ofFn (blockRoutineFor p)) ++ [PaddingRAM.code.rename padBank])[244]'hb = _
  rw [List.getElem_append_right h.le]
  simp only [h, Nat.sub_self, List.getElem_cons_zero]

def padTagFor (p : Parameters) (i : Fin 61) : ℕ :=
  let c := (p.stage i).column
  ColumnTurnsRAM.turnTag c.1 c.2.1.2 c.2.2

def padFieldsFor (p : Parameters) (l : Layout) (i : Fin 61) (k : ℕ) : List (Fin 100 × ℕ) :=
  [(tag, (padDispatchFor p).val), (padBank PaddingRAM.cursor, 0), (padBank PaddingRAM.limit, l.active),
    (padBank PaddingRAM.width, l.superWidth), (padBank PaddingRAM.strip, k),
    (padBank PaddingRAM.tag, padTagFor p i), (padBank PaddingRAM.one, 1), (padBank PaddingRAM.stride, 18)]

def padWordFor (p : Parameters) (l : Layout) (i : Fin 61) (k : ℕ) : List (Move l.side) :=
  (BlockRecords.outside l.side l.active l.superWidth k).map fun c => (p.stage i).columnAt c.succ

theorem padWord_encodedFor (p : Parameters) (l : Layout) (i : Fin 61) (k : ℕ) (hd : l.active ≤ l.side) :
    (padWordFor p l i k).map ColumnTurnsRAM.encodeMove = PaddingRAM.words l.active l.superWidth k (padTagFor p i) := by
  simp only [padWordFor, List.map_map, Function.comp_def, PaddingRAM.words, ← outside_values l.side hd, padTagFor,
    OneTurnStage.columnAt, ColumnTurnsRAM.encodeMove, Fin.val_succ]

theorem exec_padFor (p : Parameters) {w : ℕ} (l : Layout) (i : Fin 61) (k : ℕ) (x : Data 100) (hd : l.active ≤ l.side)
    (hvalues : ∀ field ∈ padFieldsFor p l i k, x.regs field.1 = field.2)
    (hspace : Fits w (x.regs output + l.active)) (hcol : Fits w (18 * (l.active + 1)))
    (hdispatch : Fits w 245) :
    let out := x.regs output
    let word := padWordFor p l i k
    ∃ y, ExecWithin w (codeFor p) x y (11 * l.side + 737) ∧
      Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      ∀ a, a < out ∨ out + word.length ≤ a → y.mem a = x.mem a := by
  let out := x.regs output
  let word := padWordFor p l i k
  let result (y : Data 100) :=
    Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      ∀ a, a < out ∨ out + word.length ≤ a → y.mem a = x.mem a
  have htag : x.regs tag = 0 + (padDispatchFor p).val := by
    simpa only [Nat.zero_add] using hvalues _ List.mem_cons_self
  have hcase (a : Data 100) (ham : a.mem = x.mem) (har : ∀ j ≠ scratch, a.regs j = x.regs j) :
      ∃ y, ExecWithin w ((routinesFor p).get (padDispatchFor p)) a y (11 * l.active + 2) ∧ result y := by
    let fs := padFieldsFor p l i k
    have hp : ∀ field ∈ fs.map Prod.fst, field ≠ scratch := by
      change ∀ field ∈ (padFields ⟨0,0,0,0,0,0,0⟩ 0 0).map Prod.fst, field ≠ scratch
      decide
    have f (j : Fin 8) : a.regs fs[j.val].1 = fs[j.val].2 :=
      (har _ (hp _ (List.mem_map_of_mem (List.getElem_mem (by exact j.isLt))))).trans
        (hvalues _ (List.getElem_mem (by exact j.isLt)))
    let z := a.comap padBank
    have hr : PaddingRAM.Registers z l.active l.superWidth k (padTagFor p i) := ⟨f 2, f 3, f 4, f 5, f 6, f 7⟩
    have hc : z.regs PaddingRAM.cursor = 0 := f 1
    have hout : z.regs PaddingRAM.dest = out := har output (by decide)
    obtain ⟨y, hy, ⟨hw, hyout, hyframe⟩, hyReg⟩ := ExecWithin.rename_post pad_inj
      (PaddingRAM.exec z hr hc hout (ColumnTurnsRAM.turnTag_lt ..) hspace hcol)
    have hyRegs (r : Fin 100) (hr : 95 ≤ r.val) (hn : r ≠ scratch) : y.regs r = x.regs r := by
      apply (hyReg r ?_).trans (har r hn)
      intro j he
      have hv := congrArg Fin.val he
      have hj := j.isLt
      unfold padBank at hv
      split at hv
      · have ho : output.val < 95 := by decide
        omega
      · change j.val = r.val at hv
        omega
    have he : word.map ColumnTurnsRAM.encodeMove = PaddingRAM.words l.active l.superWidth k (padTagFor p i) :=
      padWord_encodedFor p l i k hd
    have hl := congrArg List.length he
    rw [List.length_map] at hl
    rw [padRoutine_atFor]
    refine ⟨y, hy, ?_, ?_, hyRegs _ (by decide) (by decide), hyRegs _ (by decide) (by decide),
      hyRegs _ (by decide) (by decide), ?_⟩
    · rw [he]; exact hw
    · rw [hl]; exact hyout
    · intro addr ha
      exact (hyframe addr (by rw [← hl]; exact ha)).trans (congrFun ham addr)
  obtain ⟨y, hy, hQ⟩ := RAMDispatch.exec tag scratch (by decide) 0 (routinesFor p) (padDispatchFor p) x
    htag (by simpa using hdispatch) result hcase
  refine ⟨y, hy.mono ?_, hQ⟩
  rw [routines_lengthFor]
  omega

def standardParameters (u : ℕ) : Parameters where
  stage := stageAt
  width i := substripWidth i u
  baseline i frame := by
    have h := (stageWord_limits i).1
    have hf := SlotnetColumnFrame.framedStage_baseline_length (stageAt i) frame
    omega
  runTemplate i _ := by
    have h := (stageWord_limits i).2
    simp only [RunEmission.runTemplate, SlotnetColumnFrame.framedStage, List.length_append,
      undo_length, List.length_singleton]
    omega

theorem exec_block {w : ℕ} (l : Layout) (i : Fin 61) (k frame : ℕ) (b : SubstripInterval l.side)
    (x : Data 100) (hm : 0 < l.side) (hspace : BlockSpace l w i b (x.regs output) frame)
    (hvalues : ∀ p ∈ blockFields l i k b.first b.height frame, x.regs p.1 = p.2)
    (hdata : ∀ a, l.masks ≤ a → a < l.masks + l.side * l.side → Fits w (x.mem a)) :
    let out := x.regs output
    let word := blockWord l i k frame b x.mem
    ∃ y, ExecWithin w code x y (SubstripRAM.cost l.side b.height (GridJobs.bits l.side l.unit i) + 735) ∧
      Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧
      word.length ≤ SubstripRAM.room l.side b.height (SlotnetColumnFrame.framedStage (stageAt i) frame) ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      ∀ a, (a < l.temp ∨ l.records + l.side ≤ a) →
        (a < out ∨ out + word.length ≤ a) → y.mem a = x.mem a := by
  let p := standardParameters l.unit
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := hspace
  exact exec_blockFor p l i k frame b x hm ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
    hvalues hdata

theorem exec_pad {w : ℕ} (l : Layout) (i : Fin 61) (k : ℕ) (x : Data 100) (hd : l.active ≤ l.side)
    (hvalues : ∀ p ∈ padFields l i k, x.regs p.1 = p.2)
    (hspace : Fits w (x.regs output + l.active)) (hcol : Fits w (18 * (l.active + 1)))
    (hdispatch : Fits w 245) :
    let out := x.regs output
    let word := padWord l i k
    ∃ y, ExecWithin w code x y (11 * l.side + 737) ∧
      Block.HoldsList out (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = out + word.length ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      ∀ a, a < out ∨ out + word.length ≤ a → y.mem a = x.mem a :=
  exec_padFor (standardParameters l.unit) l i k x hd hvalues hspace hcol hdispatch

end Rubik.Cube.Slotnet61.GridStep
