module

public import Rubik.Slotnet61LookaheadTrials
public import Rubik.Slotnet61LookaheadRouteRAM
public import Rubik.Slotnet61RawTrialRecord
import all Rubik.Slotnet61RawTrialRecord
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Load a rare-bit lookup word and prepare the four-word score term. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.TrialRecord

open Cslib.WordRAM Network IntegerScores RawTrialRecord

def complementMask : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 61 => (defaultParameters i).complement)).toNat

theorem complementMask_lt : complementMask < 2 ^ 61 := by
  unfold complementMask
  apply LT.lt.trans_le (BitVec.isLt _)
  rw [List.length_ofFn]

theorem complementMask_bit (i : Fin 61) :
    complementMask.testBit i.val = (parameters i).complement := by
  change (BitVec.ofBoolListLE (List.ofFn fun j : Fin 61 =>
    (defaultParameters j).complement)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some, Fin.eta]
  rfl

noncomputable def value (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires)
    (k : OrbitLookup.Key) : ℕ := RouteRAM.value policy alphabet k ^^^ complementMask

theorem value_lt (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key) :
    value policy alphabet k < 2 ^ 61 :=
  Nat.xor_lt_two_pow (RouteRAM.value_lt policy alphabet k) complementMask_lt

noncomputable def table (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires) : ℕ → ℕ :=
  Function.extend OrbitLookup.Key.index (value policy alphabet) (fun _ => 0)

theorem table_index (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key) :
    table policy alphabet k.index = value policy alphabet k :=
  OrbitLookup.Key.index_injective.extend_apply _ _ k

theorem value_bit {m : ℕ} (policy : RoutingPolicy) (scramble : List (Move m))
    (rank : EvenWires ≃ Fin letters) (r c : Fin m) (hne : r ≠ c)
    (a b : Fin letters) (i : Fin 61) :
    (value policy rank.symm (OrbitLookup.query (decide (r < c)) b a
      (reachableColoring c.succ r.succ scramble).val)).testBit i.val =
      Selection.pairBit policy i scramble r c (rank.symm b) (rank.symm a) := by
  rw [value, Nat.testBit_xor, complementMask_bit,
    RouteRAM.value_query _ _ _ _ _ (reachableColoring c.succ r.succ scramble), RouteRAM.maskWord_bit]
  let p := pairChoices r c (rank.symm a) (rank.symm b)
  have hr : p r = rank.symm a := by simp [p, pairChoices]
  have hc : p c = rank.symm b := by simp [p, pairChoices, hne.symm]
  change rareEvent policy i (localColoring (decide (r < c)) (reachableColoring c.succ r.succ scramble)
    (rank.symm b) (rank.symm a)) = _
  rw [← hr, ← hc, ← localColoring_eq scramble r c hne p,
    Selection.pairBit_eq policy i scramble r c hne p, hr, hc]

structure Registers {m : ℕ} (e : Entry m) (u base sel ptr choice : ℕ)
    (j : Fin m) (c : Fin letters) (x : Data 18) : Prop where
  dest : x.regs ColumnTrialRecordRAM.dataBase = base
  selectors : x.regs ColumnTrialRecordRAM.selectBase = sel
  cachePtr : x.regs ColumnTrialRecordRAM.cache = ptr
  choicePtr : x.regs ColumnTrialRecordRAM.choice = choice
  columnRank : x.regs ColumnTrialRecordRAM.rank = c.val
  rowMode : x.regs ColumnTrialRecordRAM.isRow = (decide (e.column ≠ j)).toNat
  weight : x.regs ColumnTrialRecordRAM.weight = Scores.weight u e.rows.card (blockLimit e.stage u)
  stage : x.regs ColumnTrialRecordRAM.stage = e.stage.val
  unset : x.regs ColumnTrialRecordRAM.unset = Scores.unset e.stage
  on : x.regs ColumnTrialRecordRAM.on = Scores.on
  off : x.regs ColumnTrialRecordRAM.off = Scores.den
  one : x.regs ColumnTrialRecordRAM.one = 1
  two : x.regs ColumnTrialRecordRAM.two = 2

theorem exec_cell {m u w raw tableBase base sel ptr choice : ℕ} (e : Entry m)
    (policy : RoutingPolicy) (scramble : List (Move m)) (j : Fin m)
    (rank : EvenWires ≃ Fin letters) (a c : Fin letters) (x : Data 37)
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (hpack : RawOrbitRAM.PackRegisters (x.comap orbitBank) (raw + 24 * (e.column.val * m + j.val)))
    (hlook : RawOrbitRAM.LookupRegisters (x.comap orbitBank) (decide (j < e.column)) c a tableBase)
    (htable : ∀ i < OrbitLookup.tableLength, x.mem (tableBase + i) = table policy rank.symm i)
    (haddr : Fits w (raw + 24 * (m * m))) (hsize : Fits w (6 ^ 24))
    (hroom : Fits w (tableBase + OrbitLookup.tableLength)) (hm : Fits w (2 ^ 61))
    (hr : Registers e u base sel ptr choice j c (x.comap recordBank))
    (hspace : Fits w (base + 4)) (hsep : sel + 2 ≤ base) :
    ∃ y, ExecWithin w RawTrialRecord.code x y 199 ∧
      let t := Scores.trial e policy u scramble j (fun _ => none) (rank.symm a) (rank.symm c)
      y.mem base = ptr ∧ y.mem (base + 1) = t.divisor ∧ y.mem (base + 2) = t.factor ∧
      y.mem (base + 3) = Scores.weight u e.rows.card (blockLimit e.stage u) ∧
      y.mem sel = choice ∧ y.mem (sel + 1) = c.val ∧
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
  let values := value policy rank.symm
  obtain ⟨y, hy, ⟨hyMem, hyMask⟩, hyRegs⟩ := ExecWithin.rename_post orbit_injective
    (RawOrbitRAM.exec_values (x.comap orbitBank) q values (decide (j < e.column)) c a hpack hlook hcolor
      (fun k => (htable k.index k.index_lt).trans (table_index policy rank.symm k))
      (haddr.of_le (by omega)) hsize hroom)
  let v := values (OrbitLookup.query (decide (j < e.column)) c a q)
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
  have hr' : Registers e u base sel ptr choice j c (z.comap recordBank) :=
    ⟨(hreg _ (by decide)).trans hr.dest, (hreg _ (by decide)).trans hr.selectors,
      (hreg _ (by decide)).trans hr.cachePtr, (hreg _ (by decide)).trans hr.choicePtr,
      (hreg _ (by decide)).trans hr.columnRank, (hreg _ (by decide)).trans hr.rowMode,
      (hreg _ (by decide)).trans hr.weight, (hreg _ (by decide)).trans hr.stage,
      (hreg _ (by decide)).trans hr.unset, (hreg _ (by decide)).trans hr.on,
      (hreg _ (by decide)).trans hr.off, (hreg _ (by decide)).trans hr.one,
      (hreg _ (by decide)).trans hr.two⟩
  have hmask : (z.comap recordBank).regs ColumnTrialRecordRAM.mask = v := by
    change z.regs recordMask = v
    exact Data.set_regs_self ..
  obtain ⟨r, hrun, ⟨hp, hd, hn, hw, hs, hc, hf⟩, _⟩ := ExecWithin.rename_post record_injective
    (ColumnTrialRecordRAM.exec (z.comap recordBank) hr'.one hr'.two
      (hmask.symm ▸ hm.of_le (show v ≤ 2 ^ 61 from (value_lt policy rank.symm _).le)) (by rwa [hr'.selectors, hr'.dest])
      (by rwa [hr'.dest]))
  simp only [Data.comap_mem] at hp hd hn hw hs hc hf
  refine ⟨r, hy.seq (he.seq hrun), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hr'.dest, hr'.cachePtr] using hp
  · rw [hr'.dest, hr'.rowMode, hr'.unset] at hd
    by_cases h : e.column = j <;> simpa [Scores.trial, h] using hd
  · rw [hr'.dest, hr'.rowMode, hmask, hr'.stage, hr'.on, hr'.off] at hn
    by_cases h : e.column = j
    · simpa [Scores.trial, h] using hn
    · have hq : q = (reachableColoring e.column.succ j.succ scramble).val := by
        unfold q CenterPlanRAM.cellColors
        rw [ite_eq_right h]
        rfl
      rw [show v.testBit e.stage.val = Selection.pairBit policy e.stage scramble j e.column
          (rank.symm c) (rank.symm a) by
        unfold v values
        rw [hq]
        exact value_bit policy scramble rank _ _ (Ne.symm h) _ _ _] at hn
      simpa only [Scores.trial, ite_eq_right h, ne_eq, h, not_false_eq_true, decide_true, Bool.toNat_true,
        ite_true, ite_false, Scores.factor, Option.elim_some] using hn
  · simpa only [hr'.dest, hr'.weight] using hw
  · simpa only [hr'.selectors, hr'.choicePtr] using hs
  · simpa only [hr'.selectors, hr'.columnRank] using hc
  · intro k hk hl
    exact (hf k (by rwa [hr'.dest]) (by rwa [hr'.selectors])).trans (congrFun hyMem k)

end Rubik.Cube.Slotnet61.Lookahead.TrialRecord
