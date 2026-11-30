module

public import Rubik.Slotnet61RawOrbitRAM
public import Rubik.Slotnet61TrialRecords
public import Rubik.CenterPlanInput
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Build a score term from the raw colors of its local orbit and
the already computed event addresses. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.RawTrialRecord

open Cslib.WordRAM

def orbitBank (r : Fin 19) : Fin 37 := Fin.castLE (by decide) r
def recordBank (r : Fin 18) : Fin 37 := Fin.natAdd 19 r

abbrev orbitMask : Fin 37 := orbitBank RawOrbitRAM.mask
abbrev recordMask : Fin 37 := recordBank ColumnTrialRecordRAM.mask

def copyMask : Code .standard 37 := .op (.copy recordMask orbitMask)

def code : Code .standard 37 :=
  .seq (RawOrbitRAM.code.rename orbitBank) (.seq copyMask (ColumnTrialRecordRAM.code.rename recordBank))

private theorem orbit_injective : Function.Injective orbitBank := Fin.castLE_injective (by decide)

private theorem record_injective : Function.Injective recordBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem orbit_ne_record (i : Fin 19) (j : Fin 18) : orbitBank i ≠ recordBank j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = 19 + j.val at h
  have := i.isLt
  omega

theorem exec {m u w raw table base sel ptr choice : ℕ} (e : Entry m)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires)
    (ranking : EvenWires ≃ Fin letters) (a c : Fin letters) (x : Data 37)
    (hi : e.stage = 0 ∨ e.stage = 1 ∨ e.stage = 31)
    (q : Fin 24 → Network.Color)
    (hq : e.column ≠ j → q = (reachableColoring e.column.succ j.succ scramble).val)
    (hcolor : ∀ i : Fin 24, x.mem (raw + i.val) = (q i).val)
    (hpack : RawOrbitRAM.PackRegisters (x.comap orbitBank) raw)
    (hlook : RawOrbitRAM.LookupRegisters (x.comap orbitBank) (decide (j < e.column)) c a table)
    (htable : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = OrbitLookup.table ranking.symm i)
    (haddr : Fits w (raw + 23)) (hsize : Fits w (6 ^ 24))
    (hroom : Fits w (table + OrbitLookup.tableLength)) (hm : Fits w (2 ^ 61))
    (hr : TrialRecordRegisters e u base sel ptr choice j c (x.comap recordBank))
    (hspace : Fits w (base + 4)) (hsep : sel + 2 ≤ base)
    (hptr : ptr < sel) (hchoice : choice < sel) :
    ∃ y, ExecWithin w code x y 199 ∧
      let t := e.trial u scramble j p (ranking.symm a) (ranking.symm c)
      y.mem base = ptr ∧ y.mem (base + 1) = t.divisor ∧ y.mem (base + 2) = t.factor ∧
      y.mem (base + 3) = weight (11440 * u) e.rows.card (substripLimit e.stage u) ∧
      y.mem sel = choice ∧ y.mem (sel + 1) = c.val ∧
      y.mem ptr = x.mem ptr ∧ y.mem choice = x.mem choice ∧
      ∀ k, (k < base ∨ base + 4 ≤ k) → (k < sel ∨ sel + 2 ≤ k) → y.mem k = x.mem k := by
  obtain ⟨y, hy, ⟨hym, hyMask⟩, hyRegs⟩ := ExecWithin.rename_post orbit_injective
    (RawOrbitRAM.exec (x.comap orbitBank) q ranking.symm (decide (j < e.column)) c a
      hpack hlook hcolor htable haddr hsize hroom)
  let v := OrbitLookup.value ranking.symm (OrbitLookup.query (decide (j < e.column)) c a q)
  let z := y.set recordMask v
  have he : ExecWithin w copyMask y z 1 := by
    change y.regs orbitMask = v at hyMask
    simpa only [copyMask, z, hyMask] using (ExecWithin.copy (B := .standard) (w := w)
      (x := y) (d := recordMask) (s := orbitMask))
  have hreg (i : Fin 18) (h : i ≠ ColumnTrialRecordRAM.mask) :
      (z.comap recordBank).regs i = (x.comap recordBank).regs i := by
    have hn : recordBank i ≠ recordMask := fun h' => h (record_injective h')
    simp only [z, Data.comap_regs, Data.set_regs, Function.update_of_ne hn]
    exact hyRegs _ (fun j => orbit_ne_record j i)
  have hr' : TrialRecordRegisters e u base sel ptr choice j c (z.comap recordBank) :=
    ⟨(hreg _ (by decide)).trans hr.dest, (hreg _ (by decide)).trans hr.selectors,
      (hreg _ (by decide)).trans hr.cachePtr, (hreg _ (by decide)).trans hr.choicePtr,
      (hreg _ (by decide)).trans hr.columnRank, (hreg _ (by decide)).trans hr.rowMode,
      (hreg _ (by decide)).trans hr.weight, (hreg _ (by decide)).trans hr.stage,
      (hreg _ (by decide)).trans hr.unset, (hreg _ (by decide)).trans hr.on,
      (hreg _ (by decide)).trans hr.off, (hreg _ (by decide)).trans hr.one, (hreg _ (by decide)).trans hr.two⟩
  have hmask : (z.comap recordBank).regs ColumnTrialRecordRAM.mask = v := by
    change z.regs recordMask = v
    simp [z]
  have hquery (hc : e.column ≠ j) :
      (z.comap recordBank).regs ColumnTrialRecordRAM.mask = e.queryMask scramble j ranking a c := by
    rw [hmask]
    unfold v Entry.queryMask
    rw [hq hc]
  obtain ⟨r, hrun, hfields, _⟩ := ExecWithin.rename_post record_injective
    (exec_trial_record e scramble j p ranking a c (z.comap recordBank) hi hr' hquery hspace
      (hmask.symm ▸ hm.of_le (OrbitLookup.value_lt _ _).le) hsep hptr hchoice)
  have hz : z.mem = x.mem := hym
  exact ⟨r, hy.seq (he.seq hrun), by simpa only [Data.comap_mem, hz] using hfields⟩

/-- Use the corrected cube's row-major color array as the source of a score term. -/
theorem exec_cell {m u w raw table base sel ptr choice : ℕ} (e : Entry m)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires)
    (ranking : EvenWires ≃ Fin letters) (a c : Fin letters) (x : Data 37)
    (hi : e.stage = 0 ∨ e.stage = 1 ∨ e.stage = 31)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (hpack : RawOrbitRAM.PackRegisters (x.comap orbitBank) (raw + 24 * (e.column.val * m + j.val)))
    (hlook : RawOrbitRAM.LookupRegisters (x.comap orbitBank) (decide (j < e.column)) c a table)
    (htable : ∀ i < OrbitLookup.tableLength, x.mem (table + i) = OrbitLookup.table ranking.symm i)
    (haddr : Fits w (raw + 24 * (m * m))) (hsize : Fits w (6 ^ 24))
    (hroom : Fits w (table + OrbitLookup.tableLength)) (hm : Fits w (2 ^ 61))
    (hr : TrialRecordRegisters e u base sel ptr choice j c (x.comap recordBank))
    (hspace : Fits w (base + 4)) (hsep : sel + 2 ≤ base)
    (hptr : ptr < sel) (hchoice : choice < sel) :
    ∃ y, ExecWithin w code x y 199 ∧
      let t := e.trial u scramble j p (ranking.symm a) (ranking.symm c)
      y.mem base = ptr ∧ y.mem (base + 1) = t.divisor ∧ y.mem (base + 2) = t.factor ∧
      y.mem (base + 3) = weight (11440 * u) e.rows.card (substripLimit e.stage u) ∧
      y.mem sel = choice ∧ y.mem (sel + 1) = c.val ∧
      y.mem ptr = x.mem ptr ∧ y.mem choice = x.mem choice ∧
      ∀ k, (k < base ∨ base + 4 ≤ k) → (k < sel ∨ sel + 2 ≤ k) → y.mem k = x.mem k := by
  let pos := e.column.val * m + j.val
  let q := CenterPlanRAM.cellColors (execute scramble solved) e.column j
  have hpos : pos < m * m := calc
    _ < (e.column.val + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left j.isLt _
    _ ≤ _ := Nat.mul_le_mul_right _ e.column.isLt
  have hcolor (i : Fin 24) : x.mem (raw + 24 * pos + i.val) = (q i).val := by
    have h := hcolors pos hpos i
    rw [CenterPlanRAM.orbitColors_eq] at h
    exact h
  exact exec e scramble j p ranking a c x hi q
    (fun he => by
      unfold q CenterPlanRAM.cellColors
      rw [ite_eq_right he]
      exact (show _ = _ from rfl))
    hcolor hpack hlook htable (haddr.of_le (by omega)) hsize hroom hm hr hspace hsep hptr hchoice

end Rubik.Cube.Slotnet61.IntegerScores.RawTrialRecord
