module

public import Rubik.Slotnet61GeometryEnumeration
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Write the incident outside columns without scanning excluded columns. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IncidenceWriter

open Cslib.WordRAM GeometryEnumeration

abbrev index : Fin 10 := 0
abbrev limit : Fin 10 := 1
abbrev dest : Fin 10 := 2
abbrev before : Fin 10 := 3
abbrev skipped : Fin 10 := 4
abbrev one : Fin 10 := 5
abbrev stage : Fin 10 := 6
abbrev first : Fin 10 := 7
abbrev height : Fin 10 := 8
abbrev column : Fin 10 := 9

def locate : Code .standard 10 := .branch (.lt index before)
  (ram[column ← index]) (ram[column ← index + skipped])

def fields : List (Fin 10) := [stage, first, height, column]

def step : Code .standard 10 := .seq locate
  (.seq (RAMDescriptorWriter.store dest one fields) (ram[index ← index + one]))

def code : Code .standard 10 := .loop (.lt index limit) step

structure Registers (x : Data 10) {m : ℕ} (d W : ℕ) (b : Block m) : Prop where
  count : x.regs limit = d - stripHeight d W b.strip
  low : x.regs before = stripStart d W b.strip
  skip : x.regs skipped = stripHeight d W b.strip
  increment : x.regs one = 1
  stageID : x.regs stage = b.stage.val
  rowStart : x.regs first = b.interval.first
  rowCount : x.regs height = b.interval.height

def row {m : ℕ} (b : Block m) (c : ℕ) : List ℕ :=
  [b.stage.val, b.interval.first, b.interval.height, c]

private theorem locate_exec {w m d W j : ℕ} (b : Block m) (x : Data 10) (hr : Registers x d W b)
    (hi : x.regs index = j) (hj : j < d - stripHeight d W b.strip) (hfit : Fits w d) :
    ExecWithin w locate x (x.set column (outsideColumn d W b.strip j)) 3 := by
  have htest : (Cond.lt index before).Holds x ↔ j < stripStart d W b.strip := by
    simp [Cond.holds_lt, hi, hr.low]
  by_cases h : j < stripStart d W b.strip
  · have he : ExecWithin w (ram[column ← index] : Code .standard 10) x (x.set column j) 1 := by
      simpa only [hi] using (ExecWithin.copy (B := .standard) (w := w) (x := x) (d := column) (s := index))
    rw [outsideColumn, ite_eq_left h]
    exact (ExecWithin.branch_pos (htest.mpr h) he).mono (by decide)
  · let v := j + stripHeight d W b.strip
    let y := x.set column v
    have hh : outsideColumn d W b.strip j = v := ite_eq_right h
    have hval : Fits w v := hfit.of_le ((hh ▸ outsideColumn_lt hj).le)
    have he : ExecWithin w (ram[column ← index + skipped] : Code .standard 10) x y 1 := by
      ram_eval [y, v, hi, hr.skip, hval]
    rw [hh]
    exact ExecWithin.branch_neg (mt htest.mp h) he

/-- Enumerate exactly the outside columns in the order consumed by the
selector, with a constant budget per emitted incidence. -/
theorem exec {w m d W out : ℕ} (hd : d ≤ m) (b : Block m) (x : Data 10) (hr : Registers x d W b)
    (hW : 0 < W) (hi : x.regs index = 0) (ho : x.regs dest = out) (hfit : Fits w d)
    (hspace : Fits w (out + 4 * (d - stripHeight d W b.strip))) :
    let columns := BlockRecords.outside m d W b.strip
    let records := columns.flatMap fun c => row b c.val
    ∃ y, ExecWithin w code x y (15 * columns.length + 2) ∧ y.regs dest = out + records.length ∧
      Block.HoldsList out records y.mem ∧
      ∀ a, a < out ∨ out + records.length ≤ a → y.mem a = x.mem a := by
  intro columns records
  let N := d - stripHeight d W b.strip
  let record (j : ℕ) := row b (outsideColumn d W b.strip j)
  have hlen (j : ℕ) : ((List.range j).flatMap record).length = 4 * j := by
    rw [RAMDescriptorWriter.records_length (s := 4) _ record (fun _ => rfl), List.length_range, Nat.mul_comm]
  have hstep (y : Data 10) (hy : Registers y d W b) (hh : y.regs index < N)
      (hp : y.regs dest = out + ((List.range (y.regs index)).flatMap record).length) :
      let j := y.regs index
      let p := y.regs dest
      ∃ z, ExecWithin w step y z 13 ∧ Registers z d W b ∧ z.regs index = j + 1 ∧
        z.regs dest = p + (record j).length ∧ Block.HoldsList p (record j) z.mem ∧
        ∀ a, a < p ∨ p + (record j).length ≤ a → z.mem a = y.mem a := by
    let j := y.regs index
    let p := y.regs dest
    let c := outsideColumn d W b.strip j
    let t := y.set column c
    have ht : ExecWithin w locate y t 3 := locate_exec b y hy rfl hh hfit
    have htreg (r : Fin 10) (hr : r.val < 9) : t.regs r = y.regs r :=
      Data.set_regs_of_ne (fun he => by subst r; change 9 < 9 at hr; omega) _
    have hrows : fields.map t.regs = record j := by
      have h₁ := (htreg stage (by decide)).trans hy.stageID
      have h₂ := (htreg first (by decide)).trans hy.rowStart
      have h₃ := (htreg height (by decide)).trans hy.rowCount
      simp only [fields, List.map_cons, List.map_nil, h₁, h₂, h₃, t, Data.set_regs_self, record, row, c]
    have hCap : Fits w (p + fields.length) := hspace.of_le (by
      rw [hlen] at hp
      change p = out + 4 * j at hp
      change p + 4 ≤ out + 4 * N
      omega)
    have h1 := (htreg one (by decide)).trans hy.increment
    obtain ⟨u, hu, hud, hum, huf, hur⟩ := RAMDescriptorWriter.store_exec dest one t fields
      (htreg dest (by decide)) h1 (by decide) (by decide) hCap
    have hidx : u.regs index = j := (hur _ (by decide)).trans (htreg _ (by decide))
    have hone := (hur one (by decide)).trans h1
    have hjFit : Fits w (j + 1) := hfit.of_le (by change j < N at hh; dsimp [N] at hh; omega)
    let z := u.set index (j + 1)
    have hz : ExecWithin w (ram[index ← index + one] : Code .standard 10) u z 1 := by
      ram_eval [z, hidx, hone, hjFit]
    have hframe (r : Fin 10) (hr : r.val < 9) (hne : r ≠ dest) (hne' : r ≠ index) : z.regs r = y.regs r :=
      (Data.set_regs_of_ne hne' _).trans ((hur r hne).trans (htreg r hr))
    have hzr : Registers z d W b :=
      ⟨(hframe _ (by decide) (by decide) (by decide)).trans hy.count,
        (hframe _ (by decide) (by decide) (by decide)).trans hy.low,
        (hframe _ (by decide) (by decide) (by decide)).trans hy.skip,
        (hframe _ (by decide) (by decide) (by decide)).trans hy.increment,
        (hframe _ (by decide) (by decide) (by decide)).trans hy.stageID,
        (hframe _ (by decide) (by decide) (by decide)).trans hy.rowStart,
        (hframe _ (by decide) (by decide) (by decide)).trans hy.rowCount⟩
    have hlen' : (record j).length = fields.length := rfl
    refine ⟨z, ht.seq (hu.seq hz), hzr, Data.set_regs_self .., ?_, hrows ▸ hum, ?_⟩
    · have he : z.regs dest = u.regs dest := Data.set_regs_of_ne (by decide) _
      exact he.trans (hud.trans (congrArg (p + ·) hlen'.symm))
    · change ∀ a, a < p ∨ p + (record j).length ≤ a → z.mem a = y.mem a
      simpa only [hlen', show z.mem = u.mem from rfl, show t.mem = y.mem from rfl] using huf
  obtain ⟨y, hy, _, hyd, hyh, hyf⟩ := RAMDescriptorWriter.stream_exec (n := N) index limit dest step
    record (fun y => Registers y d W b) x hr hi ho (fun _ h => h.count) hstep
  have he : (List.range N).flatMap record = records := by
    change _ = columns.flatMap _
    change _ = (BlockRecords.outside m d W b.strip).flatMap _
    rw [← outsideColumns_eq hd hW]
    simp only [List.flatMap_def, outsideColumns, List.map_ofFn]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]; rfl
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, record, Function.comp_apply]
  have hc : columns.length = N := by
    change (BlockRecords.outside m d W b.strip).length = _
    rw [← outsideColumns_eq hd hW]
    exact List.length_ofFn
  rw [he] at hyd hyh hyf
  exact ⟨y, by simpa only [code, hc] using hy, hyd, hyh, hyf⟩

end Rubik.Cube.Slotnet61.IncidenceWriter
