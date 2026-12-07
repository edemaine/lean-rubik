module

public import Rubik.FlatTernaryCandidateRAM
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Run the candidate score scans described by the input row's fixed-length
records, adding each contribution to its candidate's score. -/

@[expose] public section

namespace Rubik.Flat.Ternary.CandidateScanRAM

open Cslib.WordRAM CandidateRAM

def bank (i : Fin 21) : Fin 27 := Fin.castLE (by decide) i
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 27 := 21
abbrev stop : Fin 27 := 22
abbrev one : Fin 27 := 23
abbrev slot : Fin 27 := 24
abbrev old : Fin 27 := 25
abbrev sum : Fin 27 := 26

abbrev f (r : Fin 9) : Fin 27 := bank (flagsBank r)
abbrev s (r : Fin 12) : Fin 27 := bank (scoreBank r)

structure Trial where
  layout : ScoreRAM.Layout
  yes : ℕ
  remaining : ℕ
  source : ℕ
  flagTable : ℕ
  scoreSlot : ℕ

def fields (a : Trial) : List (Fin 27 × ℕ) :=
  [(f RowFlagsRAM.index, 0),
   (f RowFlagsRAM.limit, a.layout.columns),
   (f RowFlagsRAM.source, a.source),
   (f RowFlagsRAM.target, a.layout.increments),
   (f RowFlagsRAM.table, a.flagTable),
   (f RowFlagsRAM.one, 1),
   (s ScoreRAM.index, 0),
   (s ScoreRAM.limit, a.layout.columns),
   (s ScoreRAM.counts, a.layout.counters),
   (s ScoreRAM.flags, a.layout.increments),
   (s ScoreRAM.table, a.layout.tailRow),
   (s ScoreRAM.last, a.layout.cap + 1),
   (s ScoreRAM.one, 1),
   (s ScoreRAM.output, 0),
   (slot, a.scoreSlot)]

def registers : List (Fin 27) := (fields ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0, 0⟩).map Prod.fst

@[simp] theorem fields_registers (a : Trial) : (fields a).map Prod.fst = registers := rfl

abbrev candidateOutput := bank output

def addScore : Code .standard 27 := ram[
  old ← *slot;
  sum ← old + candidateOutput;
  *slot ← sum ]

def body : Code .standard 27 := .seq (CandidateRAM.code.rename bank) addScore

def code : Code .standard 27 := RAMRegisterHeader.stream cursor stop one registers body

structure Valid (a : Trial) (w bound : ℕ) (mem : ℕ → ℕ) : Prop where
  source_disjoint : a.source + a.layout.columns ≤ a.layout.increments
  flags_disjoint : a.flagTable + 16 ≤ a.layout.increments
  counters_disjoint : a.layout.counters + a.layout.columns ≤ a.layout.increments
  tail_disjoint : a.layout.tailRow + a.layout.cap + 1 < a.layout.increments
  score_disjoint : a.scoreSlot < a.layout.increments ∨
    a.layout.increments + a.layout.columns ≤ a.scoreSlot
  space : Fits w (a.layout.increments + a.layout.columns)
  fitsScore : Fits w (a.layout.columns * 12 ^ a.remaining)
  fitsCounter : Fits w (bound + 1)
  fitsSum : Fits w (mem a.scoreSlot + total a.layout a.yes a.remaining a.source a.flagTable mem)
  yes_le : a.yes ≤ 12
  colors : ∀ j < a.layout.columns, mem (a.source + j) < 16
  flags : ∀ k < 16, mem (a.flagTable + k) ≤ 1
  counters : ∀ j < a.layout.columns, mem (a.layout.counters + j) ≤ bound
  tail : ∀ c ≤ a.layout.cap + 1,
    mem (a.layout.tailRow + c) = TailChoice.ways a.yes a.layout.cap a.remaining c

theorem body_exec {W bound : ℕ} (a : Trial) (x : Data 27)
    (hval : ∀ p ∈ fields a, x.regs p.1 = p.2) (h : Valid a W bound x.mem) :
    ∃ y, ExecWithin W body x y (23 * a.layout.columns + 7) ∧
      y.regs cursor = x.regs cursor ∧ y.regs stop = x.regs stop ∧ y.regs one = x.regs one ∧
      y.mem a.scoreSlot =
        x.mem a.scoreSlot + total a.layout a.yes a.remaining a.source a.flagTable x.mem ∧
      ∀ p, p ≠ a.scoreSlot → ¬(a.layout.increments ≤ p ∧ p < a.layout.increments + a.layout.columns) →
        y.mem p = x.mem p := by
  set l := a.layout
  have hfi : ((x.comap bank).comap flagsBank).regs RowFlagsRAM.index = 0 :=
    hval (f RowFlagsRAM.index, 0) (by simp [fields])
  have hs : ScoreRAM.Registers l ((x.comap bank).comap scoreBank) :=
    ⟨hval (s ScoreRAM.limit, l.columns) (by simp [fields, l]),
      hval (s ScoreRAM.counts, l.counters) (by simp [fields, l]),
      hval (s ScoreRAM.flags, l.increments) (by simp [fields, l]),
      hval (s ScoreRAM.table, l.tailRow) (by simp [fields, l]),
      hval (s ScoreRAM.last, l.cap + 1) (by simp [fields, l]),
      hval (s ScoreRAM.one, 1) (by simp [fields])⟩
  have hsi : ((x.comap bank).comap scoreBank).regs ScoreRAM.index = 0 :=
    hval (s ScoreRAM.index, 0) (by simp [fields])
  have hso : (x.comap bank).regs output = 0 := hval (candidateOutput, 0) (by simp [fields, candidateOutput, output])
  have hf : RowFlagsRAM.Registers ((x.comap bank).comap flagsBank) l.columns a.source l.increments a.flagTable :=
    ⟨hval (f RowFlagsRAM.limit, l.columns) (by simp [fields, l]),
      hval (f RowFlagsRAM.source, a.source) (by simp [fields]),
      hval (f RowFlagsRAM.target, l.increments) (by simp [fields, l]),
      hval (f RowFlagsRAM.table, a.flagTable) (by simp [fields]),
      hval (f RowFlagsRAM.one, 1) (by simp [fields])⟩
  obtain ⟨b, hb, ⟨hbout, hbframe⟩, hbreg⟩ := ExecWithin.rename_post bank_injective
    (CandidateRAM.exec l (x.comap bank) hf hs hfi hsi hso h.source_disjoint h.flags_disjoint
      h.counters_disjoint h.tail_disjoint h.space h.fitsScore h.fitsCounter h.yes_le h.colors h.flags h.counters h.tail)
  have hbs : b.regs slot = a.scoreSlot := (hbreg _ (fun i hi => by
    have he := congrArg Fin.val hi
    change i.val = 24 at he
    omega)).trans (hval (slot, a.scoreSlot) (by simp [fields]))
  have hread : b.mem a.scoreSlot = x.mem a.scoreSlot := hbframe _ (by
    change ¬(a.layout.increments ≤ a.scoreSlot ∧ a.scoreSlot < a.layout.increments + a.layout.columns)
    rcases h.score_disjoint with hp | hp <;> omega)
  let score := total l a.yes a.remaining a.source a.flagTable x.mem
  let fresh := x.mem a.scoreSlot + score
  let y := ((b.set old (x.mem a.scoreSlot)).set sum fresh).write a.scoreSlot fresh
  change b.regs candidateOutput = score at hbout
  have hfit : Fits W (x.mem a.scoreSlot + total l a.yes a.remaining a.source a.flagTable x.mem) := h.fitsSum
  have hcode : ExecWithin W addScore b y 3 := by
    unfold addScore
    ram_eval [y, fresh, score, hbs, hread, hbout, hfit]
  have hstable (i : Fin 27) (hi : 21 ≤ i.val) (ho : i ≠ old) (hs : i ≠ sum) : y.regs i = x.regs i := by
    have hcopy : b.regs i = x.regs i := hbreg _ (fun j hj => by
      have he := congrArg Fin.val hj
      change j.val = i.val at he
      omega)
    simp [y, Data.set_regs_of_ne, ho, hs, hcopy]
  refine ⟨y, hb.seq hcode, hstable _ (by decide) (by decide) (by decide),
    hstable _ (by decide) (by decide) (by decide), hstable _ (by decide) (by decide) (by decide),
    by simp [y, fresh, score], ?_⟩
  intro j hj hnot
  change Function.update b.mem a.scoreSlot fresh j = _
  rw [Function.update_of_ne hj]
  exact hbframe j hnot


/-- Charge both descriptor loads and native scans for a row's trials. -/
theorem exec {W bound n m base : ℕ} (trials : Fin n → Trial) (x : Data 27)
    (hx : x.regs cursor = base) (hstop : x.regs stop = base + 15 * n) (h1 : x.regs one = 1)
    (hspace : Fits W (base + 15 * n)) (hcols : ∀ i, (trials i).layout.columns = m)
    (I : ℕ → (ℕ → ℕ) → Prop) (hinit : I 0 x.mem)
    (hfields : ∀ i : Fin n, ∀ mem, I i.val mem →
      Block.HoldsList (base + 15 * i.val) ((fields (trials i)).map Prod.snd) mem)
    (hvalid : ∀ i : Fin n, ∀ mem, I i.val mem → Valid (trials i) W bound mem)
    (hadvance : ∀ i : Fin n, ∀ mem newMem, I i.val mem →
      let a := trials i
      newMem a.scoreSlot =
        mem a.scoreSlot + total a.layout a.yes a.remaining a.source a.flagTable mem →
      (∀ p, p ≠ a.scoreSlot → ¬(a.layout.increments ≤ p ∧ p < a.layout.increments + a.layout.columns) →
        newMem p = mem p) → I (i.val + 1) newMem) :
    ∃ y, ExecWithin W code x y (n * (23 * m + 40) + 2) ∧ I n y.mem := by
  let remaining (j : ℕ) := (n - j) * (23 * m + 40)
  have hrlen : registers.length = 15 := rfl
  have h :=
    RAMRegisterHeader.exec_stream cursor stop one registers body (fun i => fields (trials i))
      (fun j y => I j y.mem) (fun _ => 23 * m + 7) remaining x
      (by decide) (by decide) (by decide) (fun _ => rfl)
      (by decide) (by simpa [hrlen, Nat.mul_comm] using hspace)
      (by
        intro j hj
        have he : n - j = n - (j + 1) + 1 := by omega
        simp only [hrlen, remaining]
        rw [he, Nat.add_mul, Nat.one_mul]
        omega)
      (fun i z hz => by simpa [hrlen, Nat.mul_comm] using hfields i z.mem hz)
      (by
        intro i z a hz ham _ _ _ _ hvs
        have hv : Valid (trials i) W bound a.mem := ham ▸ hvalid i z.mem hz
        obtain ⟨y, hy, hyc, hys, hy1, hscore, hframe⟩ := body_exec _ a hvs hv
        rw [hcols i] at hy
        refine ⟨y, hy, ?_, hyc, hys, hy1⟩
        exact hadvance i z.mem y.mem hz (by simpa only [ham] using hscore)
          (by simpa only [ham] using hframe))
      (by decide) (by decide) hinit hx (by simpa [hrlen, Nat.mul_comm] using hstop) h1
  simpa only [code, remaining, Nat.sub_zero] using h

end Rubik.Flat.Ternary.CandidateScanRAM
