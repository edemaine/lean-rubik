module

public import Rubik.ColumnTrialRecordRAM
public import Rubik.Slotnet61TrialPreparation
public import Rubik.Slotnet61OrbitLookup
import Mathlib.Tactic

/-! Use a local route query and the shared weight table to form the static
part of a trial term. The cache and current assignments remain read-only. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Cslib.WordRAM

noncomputable def Entry.queryMask {m : ℕ} (e : Entry m) (scramble : List (Move m))
    (j : Fin m) (rank : EvenWires ≃ Fin letters) (a c : Fin letters) : ℕ :=
  OrbitLookup.value rank.symm (OrbitLookup.query (decide (j < e.column)) c a
    (reachableColoring e.column.succ j.succ scramble).val)

theorem Entry.trial_fields {m : ℕ} (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (rank : EvenWires ≃ Fin letters)
    (a c : Fin letters) (hi : e.stage = 0 ∨ e.stage = 1 ∨ e.stage = 31) :
    let term := e.trial u scramble j p (rank.symm a) (rank.symm c)
    (if e.column ≠ j then unset e.stage else 1) = term.divisor ∧
      (if e.column ≠ j then
        (if (e.queryMask scramble j rank a c).testBit e.stage.val then on else off)
        else 1) = term.factor := by
  by_cases hc : e.column = j
  · simp only [ite_eq_right (not_not_intro hc), Entry.trial, ite_eq_left hc, and_self]
  · have hv := OrbitLookup.value_pairBit rank.symm scramble j e.column (Ne.symm hc) c a e.stage hi
    simp only [Entry.queryMask, Entry.trial, ite_eq_left hc, ite_eq_right hc,
      factor, Option.elim_some, hv, and_self]

structure TrialRecordRegisters {m : ℕ} (e : Entry m) (u base sel ptr choice : ℕ)
    (j : Fin m) (c : Fin letters) (x : Data 18) : Prop where
  dest : x.regs ColumnTrialRecordRAM.dataBase = base
  selectors : x.regs ColumnTrialRecordRAM.selectBase = sel
  cachePtr : x.regs ColumnTrialRecordRAM.cache = ptr
  choicePtr : x.regs ColumnTrialRecordRAM.choice = choice
  columnRank : x.regs ColumnTrialRecordRAM.rank = c.val
  rowMode : x.regs ColumnTrialRecordRAM.isRow = (decide (e.column ≠ j)).toNat
  weight : x.regs ColumnTrialRecordRAM.weight =
    weight (11440 * u) e.rows.card (substripLimit e.stage u)
  stage : x.regs ColumnTrialRecordRAM.stage = e.stage.val
  unset : x.regs ColumnTrialRecordRAM.unset = unset e.stage
  on : x.regs ColumnTrialRecordRAM.on = on
  off : x.regs ColumnTrialRecordRAM.off = off
  one : x.regs ColumnTrialRecordRAM.one = 1
  two : x.regs ColumnTrialRecordRAM.two = 2

/-- Write one record in the format consumed by the verified depth step. -/
theorem exec_trial_record {m u W base sel ptr choice : ℕ} (e : Entry m)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires)
    (rank : EvenWires ≃ Fin letters) (a c : Fin letters) (x : Data 18)
    (hi : e.stage = 0 ∨ e.stage = 1 ∨ e.stage = 31)
    (hr : TrialRecordRegisters e u base sel ptr choice j c x)
    (hquery : e.column ≠ j → x.regs ColumnTrialRecordRAM.mask = e.queryMask scramble j rank a c)
    (hspace : Fits W (base + 4)) (hmask : Fits W (x.regs ColumnTrialRecordRAM.mask))
    (hsep : sel + 2 ≤ base) (hptr' : ptr < sel) (hchoice' : choice < sel) :
    ∃ y, ExecWithin W ColumnTrialRecordRAM.code x y 19 ∧
      let t := e.trial u scramble j p (rank.symm a) (rank.symm c)
      y.mem base = ptr ∧ y.mem (base + 1) = t.divisor ∧
      y.mem (base + 2) = t.factor ∧
      y.mem (base + 3) = weight (11440 * u) e.rows.card (substripLimit e.stage u) ∧
      y.mem sel = choice ∧ y.mem (sel + 1) = c.val ∧ y.mem ptr = x.mem ptr ∧
      y.mem choice = x.mem choice ∧
      ∀ k, (k < base ∨ base + 4 ≤ k) → (k < sel ∨ sel + 2 ≤ k) → y.mem k = x.mem k := by
  obtain ⟨hb, hs, hptr, hchoice, hcol, hmode, hweight, hstage, huntouched, hon, hoff, h₁, h₂⟩ := hr
  obtain ⟨y, he, hcache, hdiv, hnew, hw, hselect, hcrank, hframe⟩ :=
    ColumnTrialRecordRAM.exec x h₁ h₂ hmask (by rwa [hb, hs]) (by rwa [hb])
  have htest : x.regs ColumnTrialRecordRAM.isRow = 1 ↔ e.column ≠ j := by
    rw [hmode]
    by_cases h : e.column = j <;> simp [h]
  obtain ⟨hdiv', hnew'⟩ := e.trial_fields u scramble j p rank a c hi
  simp only [hb, hs, hptr, hchoice, hcol, hweight, htest, huntouched, hstage, hon, hoff]
    at hcache hdiv hnew hw hselect hcrank hframe
  have heq : (if e.column ≠ j then
      (if (x.regs ColumnTrialRecordRAM.mask).testBit e.stage.val then on else off) else 1) =
      (e.trial u scramble j p (rank.symm a) (rank.symm c)).factor := by
    by_cases h : e.column = j
    · simp only [Entry.trial, ite_eq_right (not_not_intro h), ite_eq_left h]
    · rw [hquery h]
      exact hnew'
  exact ⟨y, he, hcache, hdiv.trans hdiv', hnew.trans heq, hw, hselect, hcrank,
    hframe _ (Or.inl (by omega)) (Or.inl hptr'), hframe _ (Or.inl (by omega)) (Or.inl hchoice'), hframe⟩

end Rubik.Cube.Slotnet61.IntegerScores
