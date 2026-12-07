module

public import Rubik.Slotnet61GridSchedule
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Construct the compact shapes and expand them without input descriptors. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GridSetup

open Cslib.WordRAM

def shapeBank (i : Fin 22) : Fin 64 := Fin.castAdd 42 i
def scheduleBank (i : Fin 42) : Fin 64 := Fin.natAdd 22 i

def code : Code .standard 64 :=
  .seq (GridShape.code.rename shapeBank) (GridSchedule.code.rename scheduleBank)

private theorem separate (i : Fin 22) (j : Fin 42) : shapeBank i ≠ scheduleBank j := by
  intro h
  have hv := congrArg Fin.val h
  change i.val = 22 + j.val at hv
  have := i.isLt
  omega

/-- The grid setup reads size and layout registers and a constant table of
turn tags. Both the compact shape table and the headers are written by code. -/
theorem exec {w base out tags : ℕ} (l : GridStep.Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit)
    (x : Data 64)
    (shape : GridShape.Registers (x.comap shapeBank) l.side l.active l.unit l.superWidth)
    (sh0 : (x.comap shapeBank).regs GridShape.index = 0)
    (shBase : (x.comap shapeBank).regs GridShape.dest = base)
    (c : GridSchedule.Constants (x.comap scheduleBank) l tags)
    (scBase : (x.comap scheduleBank).regs GridSchedule.cursor = base)
    (scOut : (x.comap scheduleBank).regs GridSchedule.dest = out)
    (scStop : (x.comap scheduleBank).regs GridSchedule.stop = base + 7 * GridShape.size l.side l.superWidth)
    (htag : ∀ i : Fin 61, x.mem (tags + i.val) = GridStep.padTag i)
    (htagBelow : tags + 61 ≤ base)
    (hshapeBelow : base + 7 * GridShape.size l.side l.superWidth ≤ out)
    (hshape1 : Fits w (l.side + l.superWidth + 1)) (hshape2 : Fits w (11264 * l.unit))
    (hfit : Fits w (out + (GridJobs.jobs hd l.unit l.superWidth).length * GridHeaders.registers.length))
    (hspace : ∀ i, GridStageHeaders.Space w l i)
    (hbits : ∀ i, Fits w (GridJobs.bits l.side l.unit i)) :
    let jobs := GridJobs.jobs hd l.unit l.superWidth
    ∃ y, ExecWithin w code x y (64211 * (l.side + 1) ^ 2) ∧
      (y.comap scheduleBank).regs GridSchedule.dest = out + jobs.length * GridHeaders.registers.length ∧
      (∀ i : Fin jobs.length, Block.HoldsList (out + i.val * GridHeaders.registers.length)
        ((GridHeaders.fields l (jobs.get i)).map Prod.snd) y.mem) ∧
      ∀ a, a < base ∨ (base + 7 * GridShape.size l.side l.superWidth ≤ a ∧
        (a < out ∨ out + jobs.length * GridHeaders.registers.length ≤ a)) → y.mem a = x.mem a := by
  intro jobs
  let n := GridShape.size l.side l.superWidth
  let s := GridHeaders.registers.length
  let f (job : GridJobs.Job l.side) := (GridHeaders.fields l job).map Prod.snd
  have hlen (j : GridJobs.Job l.side) : (f j).length = s := by
    simp only [f, s, List.length_map, ← GridHeaders.fields_registers l j]
  obtain ⟨a, ha, ⟨hshape, haf⟩, hregs⟩ := ExecWithin.rename_post (Fin.castAdd_injective 22 42)
    (GridShape.exec (out := base) (x.comap shapeBank) shape hd hu sh0 shBase hshape1 hshape2
      (hfit.of_le (hshapeBelow.trans (Nat.le_add_right ..))))
  have hsame : (a.comap scheduleBank).regs = (x.comap scheduleBank).regs :=
    funext fun j => hregs _ (fun i => separate i j)
  have hc : GridSchedule.Constants (a.comap scheduleBank) l tags := by
    cases c
    constructor <;> rw [hsame] <;> assumption
  have ht (i : Fin 61) : (a.comap scheduleBank).mem (tags + i.val) = GridStep.padTag i :=
    (haf _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le htagBelow))).trans (htag i)
  have hscStop : (a.comap scheduleBank).regs GridSchedule.stop = base + n * GridSchedule.registers.length := by
    rw [hsame, scStop]
    change base + 7 * n = base + n * 7
    rw [Nat.mul_comm]
  have hb : base + n * GridSchedule.registers.length ≤ out := by
    change base + n * 7 ≤ out
    rwa [Nat.mul_comm]
  obtain ⟨y, hy, ⟨hdest, hwords, hyf⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 42 22)
    (GridSchedule.exec l hd (a.comap scheduleBank) hc (by rwa [hsame]) (by rwa [hsame]) hscStop
      hshape ht hb (htagBelow.trans ((Nat.le_add_right ..).trans hshapeBelow)) hfit hspace hbits)
  have hs : n ≤ 61 * (l.side + 1) := by
    change (l.side / l.superWidth + 1) * 61 ≤ _
    have := Nat.div_le_self l.side l.superWidth
    omega
  have hq : l.side + 1 ≤ (l.side + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have he : 69 * n + 2 + 60000 * (l.side + 1) ^ 2 ≤ 64211 * (l.side + 1) ^ 2 := by omega
  refine ⟨y, (ha.seq hy).mono he, hdest, (RAMDescriptorWriter.holds_records_iff f hlen).mp hwords, ?_⟩
  intro addr haddr
  have hlen' : (jobs.flatMap f).length = jobs.length * s := RAMDescriptorWriter.records_length jobs f hlen
  apply (hyf addr ?_).trans
  · exact haf _ (haddr.imp id And.left)
  · rw [hlen']
    rcases haddr with h | h
    · exact .inl (h.trans_le ((Nat.le_add_right ..).trans hshapeBelow))
    · exact h.2

def codeFor (table : List (ℕ × ℕ)) : Code .standard 64 :=
  .seq ((GridShape.codeFor table).rename shapeBank) (GridSchedule.code.rename scheduleBank)

def timeCoeff (table : List (ℕ × ℕ)) : ℕ := (3 * table.length + 36) * 61 + 60000 + 2

/-- The grid setup reads size and layout registers and a constant table of
turn tags. Both the compact shape table and the headers are written by code. -/
theorem execFor {w base out tags : ℕ} (cfg : GridStep.Parameters) (table : List (ℕ × ℕ))
    (cap : ℕ) (hcap : 176 ≤ cap) (hcaps : ∀ e ∈ table, e.1 ≤ cap ∧ 0 < e.2 ∧ e.2 ≤ cap)
    (l : GridStep.Layout) (hwidth : ∀ i : Fin 61, GridShape.widthFactorOf i.val table * l.unit = cfg.width i) (hd : l.active ≤ l.side) (hu : 0 < l.unit)
    (x : Data 64)
    (shape : GridShape.Registers (x.comap shapeBank) l.side l.active l.unit l.superWidth)
    (sh0 : (x.comap shapeBank).regs GridShape.index = 0)
    (shBase : (x.comap shapeBank).regs GridShape.dest = base)
    (c : GridSchedule.Constants (x.comap scheduleBank) l tags)
    (scBase : (x.comap scheduleBank).regs GridSchedule.cursor = base)
    (scOut : (x.comap scheduleBank).regs GridSchedule.dest = out)
    (scStop : (x.comap scheduleBank).regs GridSchedule.stop = base + 7 * GridShape.size l.side l.superWidth)
    (htag : ∀ i : Fin 61, x.mem (tags + i.val) = GridStep.padTagFor cfg i)
    (htagBelow : tags + 61 ≤ base)
    (hshapeBelow : base + 7 * GridShape.size l.side l.superWidth ≤ out)
    (hshape1 : Fits w (l.side + l.superWidth + 1)) (hshape2 : Fits w (cap * l.unit))
    (hfit : Fits w (out + (GridJobs.jobsFor hd cfg.width l.superWidth).length * GridHeaders.registers.length))
    (hspace : ∀ i, GridStageHeaders.SpaceFor cfg w l i)
    (hbits : ∀ i, Fits w (GridJobs.bitsFor l.side cfg.width i)) :
    let jobs := GridJobs.jobsFor hd cfg.width l.superWidth
    ∃ y, ExecWithin w (codeFor table) x y (timeCoeff table * (l.side + 1) ^ 2) ∧
      (y.comap scheduleBank).regs GridSchedule.dest = out + jobs.length * GridHeaders.registers.length ∧
      (∀ i : Fin jobs.length, Block.HoldsList (out + i.val * GridHeaders.registers.length)
        ((GridHeaders.fieldsFor cfg l (jobs.get i)).map Prod.snd) y.mem) ∧
      ∀ a, a < base ∨ (base + 7 * GridShape.size l.side l.superWidth ≤ a ∧
        (a < out ∨ out + jobs.length * GridHeaders.registers.length ≤ a)) → y.mem a = x.mem a := by
  intro jobs
  let n := GridShape.size l.side l.superWidth
  let s := GridHeaders.registers.length
  let f (job : GridJobs.Job l.side) := (GridHeaders.fieldsFor cfg l job).map Prod.snd
  have hlen (j : GridJobs.Job l.side) : (f j).length = s := by
    simp only [f, s, List.length_map, ← GridHeaders.fieldsFor_registers cfg l j]
  obtain ⟨a, ha, ⟨hshape, haf⟩, hregs⟩ := ExecWithin.rename_post (Fin.castAdd_injective 22 42)
    (GridShape.execFor (out := base) table cap hcap hcaps (x.comap shapeBank) shape hd hu sh0 shBase hshape1 hshape2
      (hfit.of_le (hshapeBelow.trans (Nat.le_add_right ..))))
  have hsame : (a.comap scheduleBank).regs = (x.comap scheduleBank).regs :=
    funext fun j => hregs _ (fun i => separate i j)
  have hc : GridSchedule.Constants (a.comap scheduleBank) l tags := by
    cases c
    constructor <;> rw [hsame] <;> assumption
  have ht (i : Fin 61) : (a.comap scheduleBank).mem (tags + i.val) = GridStep.padTagFor cfg i :=
    (haf _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le htagBelow))).trans (htag i)
  have hscStop : (a.comap scheduleBank).regs GridSchedule.stop = base + n * GridSchedule.registers.length := by
    rw [hsame, scStop]
    change base + 7 * n = base + n * 7
    rw [Nat.mul_comm]
  have hb : base + n * GridSchedule.registers.length ≤ out := by
    change base + n * 7 ≤ out
    rwa [Nat.mul_comm]
  obtain ⟨y, hy, ⟨hdest, hwords, hyf⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 42 22)
    (GridSchedule.execFor cfg l hd (a.comap scheduleBank) hc (by rwa [hsame]) (by rwa [hsame]) hscStop
      (fun j hj => GridSchedule.shapeWords_eq cfg l table hwidth j ▸ hshape j hj) ht hb (htagBelow.trans ((Nat.le_add_right ..).trans hshapeBelow)) hfit hspace hbits)
  have hs : n ≤ 61 * (l.side + 1) := by
    change (l.side / l.superWidth + 1) * 61 ≤ _
    have := Nat.div_le_self l.side l.superWidth
    omega
  have hq : l.side + 1 ≤ (l.side + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h₁ := Nat.mul_le_mul_left (3 * table.length + 36) hs
  have h₂ := Nat.mul_le_mul_left ((3 * table.length + 36) * 61) hq
  have h₃ : 1 ≤ (l.side + 1) ^ 2 := pow_pos (Nat.succ_pos _) _
  have he : (3 * table.length + 36) * n + 2 + 60000 * (l.side + 1) ^ 2 ≤
      timeCoeff table * (l.side + 1) ^ 2 := by
    have hN : (3 * table.length + 36) * n ≤ ((3 * table.length + 36) * 61) * (l.side + 1) ^ 2 :=
      h₁.trans (by rw [← Nat.mul_assoc]; exact h₂)
    calc
      _ ≤ ((3 * table.length + 36) * 61) * (l.side + 1) ^ 2 + 2 * (l.side + 1) ^ 2 +
        60000 * (l.side + 1) ^ 2 :=
        Nat.add_le_add_right (Nat.add_le_add hN (Nat.mul_le_mul_left 2 h₃)) _
      _ = _ := by unfold timeCoeff; ring
  refine ⟨y, (ha.seq hy).mono he, hdest, (RAMDescriptorWriter.holds_records_iff f hlen).mp hwords, ?_⟩
  intro addr haddr
  have hlen' : (jobs.flatMap f).length = jobs.length * s := RAMDescriptorWriter.records_length jobs f hlen
  apply (hyf addr ?_).trans
  · exact haf _ (haddr.imp id And.left)
  · rw [hlen']
    rcases haddr with h | h
    · exact .inl (h.trans_le ((Nat.le_add_right ..).trans hshapeBelow))
    · exact h.2

end Rubik.Cube.Slotnet61.GridSetup
