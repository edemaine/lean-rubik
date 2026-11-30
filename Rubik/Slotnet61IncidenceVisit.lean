module

public import Rubik.Slotnet61IncidenceWriter
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Visit one block at the current depth. A row incidence enumerates the
outside columns, and a column incidence writes a single record. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IncidenceVisit

open Cslib.WordRAM GeometryEnumeration

abbrev bank (i : Fin 10) : Fin 16 := Fin.castAdd 6 i
abbrev index := bank IncidenceWriter.index
abbrev limit := bank IncidenceWriter.limit
abbrev dest := bank IncidenceWriter.dest
abbrev before := bank IncidenceWriter.before
abbrev skipped := bank IncidenceWriter.skipped
abbrev one := bank IncidenceWriter.one
abbrev stage := bank IncidenceWriter.stage
abbrev first := bank IncidenceWriter.first
abbrev height := bank IncidenceWriter.height
abbrev column := bank IncidenceWriter.column
abbrev depth : Fin 16 := 10
abbrev active : Fin 16 := 11
abbrev strip : Fin 16 := 12
abbrev depthStrip : Fin 16 := 13
abbrev rowEnd : Fin 16 := 14
abbrev width : Fin 16 := 15

def skip : Code .standard 16 := ram[dest ← dest]

def singleton : Code .standard 16 := .seq (ram[column ← depth])
  (RAMDescriptorWriter.store dest one (IncidenceWriter.fields.map bank))

def columnCase : Code .standard 16 := .branch (.lt depth active)
  (.branch (.eq depthStrip strip) skip singleton) skip

def rowCase : Code .standard 16 := IncidenceWriter.code.rename bank

def choose : Code .standard 16 := .branch (.lt depth first) columnCase
  (.branch (.lt depth rowEnd) rowCase columnCase)

def code : Code .standard 16 := .seq (ram[rowEnd ← first + height]) choose

structure Registers (x : Data 16) {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) : Prop where
  rowRegs : IncidenceWriter.Registers (x.comap bank) d W b
  fromStart : x.regs index = 0
  depthVal : x.regs depth = j.val
  activeCount : x.regs active = d
  stripVal : x.regs strip = b.strip
  depthStripVal : x.regs depthStrip = j.val / W

def words {m : ℕ} (d W : ℕ) (j : Fin m) (b : Block m) : List ℕ :=
  (b.columnsAt d W j).flatMap fun c => IncidenceWriter.row b c.val

private def Result {m : ℕ} (x y : Data 16) (b : Block m) (cs : List (Fin m)) : Prop :=
  let out := x.regs dest
  let emitted := cs.flatMap fun c => IncidenceWriter.row b c.val
  y.regs dest = out + emitted.length ∧ Block.HoldsList out emitted y.mem ∧
    (∀ a, a < out ∨ out + emitted.length ≤ a → y.mem a = x.mem a) ∧
    ∀ i : Fin 16, 10 ≤ i.val → y.regs i = x.regs i

private theorem skip_exec {w : ℕ} (x : Data 16) :
    ExecWithin w skip x x 1 := by
  have h : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
  simpa only [skip, h] using (ExecWithin.copy (w := w) (B := .standard) (x := x) (d := dest) (s := dest))

private theorem no_result {m : ℕ} (x : Data 16) (b : Block m) : Result x x b [] :=
  ⟨(Nat.add_zero _).symm, Block.holdsList_nil (x.regs dest) x.mem, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem singleton_exec {w m d W : ℕ} (x : Data 16) (j : Fin m) (b : Block m)
    (h : Registers x d W j b) (hf : Fits w (x.regs dest + 4)) :
    ∃ y, ExecWithin w singleton x y 10 ∧ Result x y b [j] := by
  let t := x.set column j.val
  have ht : ExecWithin w (ram[column ← depth] : Code .standard 16) x t 1 := by
    simpa only [t, h.depthVal] using (ExecWithin.copy (w := w) (B := .standard) (x := x) (d := column) (s := depth))
  have hdest : t.regs dest = x.regs dest := Data.set_regs_of_ne (by decide) _
  have hone : t.regs one = 1 := (Data.set_regs_of_ne (by decide) _).trans h.rowRegs.increment
  have hstage : t.regs stage = b.stage.val := (Data.set_regs_of_ne (by decide) _).trans h.rowRegs.stageID
  have hfirst : t.regs first = b.interval.first := (Data.set_regs_of_ne (by decide) _).trans h.rowRegs.rowStart
  have hheight : t.regs height = b.interval.height := (Data.set_regs_of_ne (by decide) _).trans h.rowRegs.rowCount
  have hcolumn : t.regs column = j.val := Data.set_regs_self ..
  let fs := IncidenceWriter.fields.map bank
  have hvals : fs.map t.regs = IncidenceWriter.row b j.val := by
    simp only [fs, IncidenceWriter.fields, List.map_cons, List.map_nil, hstage, hfirst, hheight,
      hcolumn, IncidenceWriter.row]
  obtain ⟨y, hy, hyd, hym, hyf, hyr⟩ := RAMDescriptorWriter.store_exec dest one t fs hdest
    hone (by decide) (by decide) hf
  refine ⟨y, ht.seq hy, hyd, ?_, hyf, ?_⟩
  · rw [hvals] at hym
    exact hym
  · intro i hi
    exact (hyr _ (fun he => by subst i; change 10 ≤ 2 at hi; omega)).trans
      (Data.set_regs_of_ne (fun he => by subst i; change 10 ≤ 9 at hi; omega) _)

private theorem column_exec {w m d W : ℕ} (x : Data 16) (j : Fin m) (b : Block m)
    (h : Registers x d W j b)
    (hf : j.val < d → j.val / W ≠ b.strip → Fits w (x.regs dest + 4)) :
    ∃ y, ExecWithin w columnCase x y 13 ∧ Result x y b
      (if j.val < d ∧ j.val / W ≠ b.strip then [j] else []) := by
  have hdTest : (Cond.lt depth active).Holds x ↔ j.val < d := by
    simp [Cond.holds_lt, h.depthVal, h.activeCount]
  have hsTest : (Cond.eq depthStrip strip).Holds x ↔ j.val / W = b.strip := by
    simp [Cond.holds_eq, h.depthStripVal, h.stripVal]
  by_cases hd : j.val < d
  · by_cases hs : j.val / W = b.strip
    · refine ⟨x, ?_, by simpa only [hs, ne_self_iff_false, and_false, ite_false] using no_result x b⟩
      exact ((ExecWithin.branch_pos (hdTest.mpr hd)
        (ExecWithin.branch_pos (hsTest.mpr hs) (skip_exec x))).mono (by decide))
    · obtain ⟨y, hy, hr⟩ := singleton_exec x j b h (hf hd hs)
      refine ⟨y, ?_, by simpa only [ite_eq_left (And.intro hd hs)] using hr⟩
      exact ExecWithin.branch_pos (hdTest.mpr hd) (ExecWithin.branch_neg (mt hsTest.mp hs) hy)
  · refine ⟨x, ?_, by simpa only [hd, false_and, ite_false] using no_result x b⟩
    exact (ExecWithin.branch_neg (mt hdTest.mp hd) (skip_exec x)).mono (by decide)

private theorem row_exec {w m d W : ℕ} (x : Data 16) (j : Fin m) (b : Block m)
    (hd : d ≤ m) (hW : 0 < W) (h : Registers x d W j b) (hfit : Fits w m)
    (hf : Fits w (x.regs dest + ((BlockRecords.outside m d W b.strip).flatMap
      fun c => IncidenceWriter.row b c.val).length)) :
    ∃ y, ExecWithin w rowCase x y (15 * (BlockRecords.outside m d W b.strip).length + 2) ∧
      Result x y b (BlockRecords.outside m d W b.strip) := by
  have hspace : Fits w (x.regs dest + 4 * (d - stripHeight d W b.strip)) := by
    have he := RAMDescriptorWriter.records_length (s := 4) (BlockRecords.outside m d W b.strip)
      (fun c => IncidenceWriter.row b c.val) (fun _ => rfl)
    have hlen : (BlockRecords.outside m d W b.strip).length = d - stripHeight d W b.strip := by
      rw [← outsideColumns_eq hd hW, outsideColumns, List.length_ofFn]
    rw [hlen, Nat.mul_comm _ 4] at he
    rwa [← he]
  obtain ⟨y, hy, ⟨hyout, hym, hyf⟩, hreg⟩ := ExecWithin.rename_post (Fin.castAdd_injective 10 6)
    (IncidenceWriter.exec hd b (x.comap bank) h.rowRegs hW h.fromStart rfl (hfit.of_le hd) hspace)
  refine ⟨y, hy, hyout, hym, hyf, ?_⟩
  intro i hi
  exact hreg i (fun k he => by have hk := k.isLt; have he' := congrArg Fin.val he; change k.val = i.val at he'; omega)

/-- The stencil uses constant time in addition to time proportional to the
number of incidences actually emitted. -/
theorem exec {w m d W : ℕ} (x : Data 16) (j : Fin m) (b : Block m)
    (hd : d ≤ m) (hW : 0 < W) (h : Registers x d W j b) (hfit : Fits w m)
    (hf : Fits w (x.regs dest + (words d W j b).length)) :
    ∃ y, ExecWithin w code x y (18 + 15 * (b.columnsAt d W j).length) ∧
      y.regs dest = x.regs dest + (words d W j b).length ∧
      Block.HoldsList (x.regs dest) (words d W j b) y.mem ∧
      (∀ a, a < x.regs dest ∨ x.regs dest + (words d W j b).length ≤ a → y.mem a = x.mem a) ∧
      ∀ i : Fin 16, 10 ≤ i.val → i ≠ rowEnd → y.regs i = x.regs i := by
  let r := b.interval.first + b.interval.height
  let t := x.set rowEnd r
  have ht : ExecWithin w (ram[rowEnd ← first + height] : Code .standard 16) x t 1 := by
    have ha : x.regs first = b.interval.first := h.rowRegs.rowStart
    have hb : x.regs height = b.interval.height := h.rowRegs.rowCount
    have hr : Fits w r := hfit.of_le b.interval.fit
    ram_eval [t, r, ha, hb, hr]
  have hbank : t.comap bank = x.comap bank := Data.comap_set_of_forall_ne x rowEnd r (fun i he => by
    have hval := congrArg Fin.val he
    change i.val = 14 at hval
    omega)
  have hd' : t.regs dest = x.regs dest := Data.set_regs_of_ne (by decide) _
  have ht' : Registers t d W j b :=
    ⟨hbank ▸ h.rowRegs, (Data.set_regs_of_ne (by decide) _).trans h.fromStart,
      (Data.set_regs_of_ne (by decide) _).trans h.depthVal,
      (Data.set_regs_of_ne (by decide) _).trans h.activeCount,
      (Data.set_regs_of_ne (by decide) _).trans h.stripVal,
      (Data.set_regs_of_ne (by decide) _).trans h.depthStripVal⟩
  have hlo : (Cond.lt depth first).Holds t ↔ j.val < b.interval.first := by
    have he : t.regs first = b.interval.first := ht'.rowRegs.rowStart
    simp [Cond.holds_lt, ht'.depthVal, he]
  have hhi : (Cond.lt depth rowEnd).Holds t ↔ j.val < r := by
    rw [Cond.holds_lt, ht'.depthVal]
    exact Iff.of_eq (congrArg (j.val < ·) (Data.set_regs_self ..))
  let cs := b.columnsAt d W j
  let cols := if j.val < d ∧ j.val / W ≠ b.strip then [j] else []
  have hfinish {y : Data 16} (hh : ExecWithin w choose t y (17 + 15 * cs.length))
      (hy : Result t y b cs) : ∃ y, ExecWithin w code x y (18 + 15 * cs.length) ∧
        y.regs dest = x.regs dest + (words d W j b).length ∧
        Block.HoldsList (x.regs dest) (words d W j b) y.mem ∧
        (∀ a, a < x.regs dest ∨ x.regs dest + (words d W j b).length ≤ a → y.mem a = x.mem a) ∧
        ∀ i : Fin 16, 10 ≤ i.val → i ≠ rowEnd → y.regs i = x.regs i := by
    obtain ⟨hyout, hym, hyf, hyr⟩ := hy
    change y.regs dest = t.regs dest + (words d W j b).length at hyout
    change Block.HoldsList (t.regs dest) (words d W j b) y.mem at hym
    change ∀ a, a < t.regs dest ∨ t.regs dest + (words d W j b).length ≤ a → y.mem a = x.mem a at hyf
    rw [hd'] at hyout hym hyf
    exact ⟨y, (ht.seq hh).mono (by omega), hyout, hym, hyf,
      fun i hi hn => (hyr i hi).trans (Data.set_regs_of_ne hn _)⟩
  have col (he : cs = cols) : ∃ y, ExecWithin w columnCase t y 13 ∧ Result t y b cs := by
    rw [he]
    apply column_exec t j b ht'
    intro ha hs
    rw [hd']
    have hwords : words d W j b = IncidenceWriter.row b j.val := by
      change cs.flatMap _ = _
      rw [he]
      simp [cols, ha, hs]
    simpa only [hwords, show (IncidenceWriter.row b j.val).length = 4 from rfl] using hf
  by_cases hl : j.val < b.interval.first
  · obtain ⟨y, hy, hres⟩ := col (ite_eq_right (by omega))
    exact hfinish ((ExecWithin.branch_pos (hlo.mpr hl) hy).mono (by omega)) hres
  · by_cases hh : j.val < r
    · have he : cs = BlockRecords.outside m d W b.strip := ite_eq_left ⟨by omega, hh⟩
      obtain ⟨y, hy, hres⟩ := row_exec t j b hd hW ht' hfit (by
        rw [hd']
        change Fits w (x.regs dest + (cs.flatMap _).length) at hf
        rwa [he] at hf)
      rw [← he] at hy hres
      exact hfinish ((ExecWithin.branch_neg (mt hlo.mp hl)
        (ExecWithin.branch_pos (hhi.mpr hh) hy)).mono (by omega)) hres
    · obtain ⟨y, hy, hres⟩ := col (ite_eq_right (fun hb => hh hb.2))
      exact hfinish ((ExecWithin.branch_neg (mt hlo.mp hl)
        (ExecWithin.branch_neg (mt hhi.mp hh) hy)).mono (by omega)) hres

end Rubik.Cube.Slotnet61.IncidenceVisit
