module

public import Rubik.Slotnet61IntegerSelection
public import Rubik.ColumnSelectionRAM
import Mathlib.Tactic

/-! A trial reads immutable cache entries and scores only incident events.
The layout can retain all column letters, including zero-weight terms. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Cslib.WordRAM Finset

structure TrialTerm where
  divisor : ℕ
  factor : ℕ
  weight : ℕ

def TrialTerm.value (t : TrialTerm) (cache : ℕ) : ℕ :=
  cache / t.divisor * t.factor * t.weight

variable {m : ℕ}

def letterWeight {A : Type*} [DecidableEq A] (q scale : ℕ) (chosen : Option A) (c : A) : ℕ :=
  chosen.elim scale fun a => if c = a then scale * q else 0

private theorem sum_letterWeight {A : Type*} [Fintype A] [DecidableEq A]
    (q scale : ℕ) (chosen : Option A) (cache : A → ℕ) :
    (∑ c, cache c * letterWeight q scale chosen c) =
      scale * chosen.elim (∑ c, cache c) (fun c => q * cache c) := by
  cases chosen with
  | none =>
    simp only [letterWeight, Option.elim_none, ← sum_mul]
    exact Nat.mul_comm _ _
  | some a =>
    simp only [letterWeight, Option.elim_some, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ac_rfl

noncomputable def Entry.trial (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires) : TrialTerm :=
  let w := weight (11440 * u) e.rows.card (substripLimit e.stage u)
  if e.column = j then
    ⟨1, 1, letterWeight letters w (some a) c⟩
  else
    ⟨unset e.stage, factor e.stage scramble j e.column c (some a),
      letterWeight letters w (p e.column) c⟩

theorem Entry.trial_divisor_pos (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires) :
    0 < (e.trial u scramble j p a c).divisor := by
  unfold Entry.trial
  split
  · exact Nat.one_pos
  · exact unset_pos _

theorem Entry.score_trial (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (ht : e.touched j = true) (hc : e.column ∉ e.rows) (hp : p j = none) :
    (∑ c, (e.trial u scramble j p a c).value (product e.stage scramble e.rows e.column p c)) =
      score (11440 * u) e.stage u scramble e.rows e.column (Function.update p j (some a)) := by
  let w := weight (11440 * u) e.rows.card (substripLimit e.stage u)
  let prod := product e.stage scramble e.rows e.column p
  by_cases he : e.column = j
  · have hscore := score_column_trial (11440 * u) e.stage u scramble e.rows e.column hc p a
    rw [← he, hscore]
    simp only [Entry.trial, ↓reduceIte, TrialTerm.value, Nat.div_one, Nat.mul_one]
    change (∑ c, prod c * letterWeight letters w (some a) c) = w * (letters * prod a)
    exact sum_letterWeight letters w (some a) prod
  · have hj : j ∈ e.rows := by
      simp only [Entry.touched, decide_eq_true_eq] at ht
      exact ht.resolve_left (Ne.symm he)
    rw [score_row_trial _ _ _ _ _ _ hc _ _ hj hp]
    simp only [Entry.trial, ite_eq_right he, TrialTerm.value, cachedScore]
    exact sum_letterWeight letters w (p e.column) _

/-- The complete score is a sum of one term per adjacent event and column letter. -/
theorem score_adjacent_trials (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) (hv : ∀ b ∈ blocks, b.Valid u)
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires) (hp : p j = none) :
    ((adjacent blocks j).map fun e =>
      ∑ c, (e.trial u scramble j p a c).value (product e.stage scramble e.rows e.column p c)).sum =
      incidentScore u scramble blocks j (Function.update p j (some a)) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨hentry, ht⟩ := List.mem_filter.mp he
  apply e.score_trial u scramble j p a ht _ hp
  obtain ⟨b, hb, hcols⟩ := List.mem_flatMap.mp hentry
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcols
  exact (hv b hb).2.2 c hc

noncomputable def trialList (blocks : List (SelectionBlock m)) (j : Fin m) : List (Entry m × EvenWires) :=
  (adjacent blocks j).flatMap fun e => (univ : Finset EvenWires).toList.map (e, ·)

theorem trialList_length (blocks : List (SelectionBlock m)) (j : Fin m) :
    (trialList blocks j).length = letters * (adjacent blocks j).length := by
  simp only [trialList, List.length_flatMap, List.length_map, length_toList, card_univ, ← letters_eq]
  change (List.map (Function.const _ letters) _).sum = _
  rw [List.map_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- The scan and commit instruction budgets for all depths, with the trial
buffers already available. The bounds include both final loop tests. -/
def scanAndCommitTime (blocks : List (SelectionBlock m)) : ℕ :=
  ∑ j : Fin m,
    let terms := letters * (adjacent blocks j).length
    ((17 * terms + 11) * letters + 14 * terms + 8)

theorem gridScanAndCommitTime_le {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) :
    scanAndCommitTime (gridSelection u W D) ≤
      (682 * letters ^ 2 + 11 * letters + 8) * m ^ 2 := by
  let blocks := gridSelection u W D
  have hq : 1 ≤ letters := by rw [letters_eq]; exact Fintype.card_pos
  have hlen (j : Fin m) : (trialList blocks j).length ≤
      letters * (trialList blocks j).length := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (trialList blocks j).length hq
  have hterms : (∑ j : Fin m, letters * (trialList blocks j).length) ≤
      22 * letters ^ 2 * m ^ 2 := by
    simpa only [trialList_length, trialTerms] using gridTrialTerms_le hu D scramble
  have hm : m ≤ m ^ 2 := by cases m <;> nlinarith
  calc
    _ ≤ ∑ j : Fin m, (31 * (letters * (trialList blocks j).length) + (11 * letters + 8)) := by
      simp only [scanAndCommitTime, ← trialList_length]
      apply Finset.sum_le_sum
      intro j _
      have := Nat.mul_le_mul_left 14 (hlen j)
      nlinarith
    _ = 31 * (∑ j : Fin m, letters * (trialList blocks j).length) + (11 * letters + 8) * m := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      exact congrArg (_ + ·) (Nat.mul_comm _ _)
    _ ≤ 31 * (22 * letters ^ 2 * m ^ 2) + (11 * letters + 8) * m ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hterms) (Nat.mul_le_mul_left _ hm)
    _ = _ := by ring

noncomputable def trialValue (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (entry : Entry m × EvenWires) : ℕ :=
  let (e, c) := entry
  (e.trial u scramble j p a c).value (product e.stage scramble e.rows e.column p c)

theorem sum_trialList (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (hp : p j = none) :
    ((trialList blocks j).map (trialValue u scramble j p a)).sum =
      incidentScore u scramble blocks j (Function.update p j (some a)) := by
  rw [trialList, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  rw [← score_adjacent_trials u scramble blocks hv j p a hp]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_def, List.map_map]
  rw [← List.sum_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

def PreparedTrial (mem : ℕ → ℕ) (src u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (xs : List (Entry m × EvenWires)) : Prop :=
  ∀ i : Fin xs.length,
    let e := (xs.get i).1
    let c := (xs.get i).2
    let t := e.trial u scramble j p a c
    let addr := src + 4 * i.val
    mem (mem addr) = product e.stage scramble e.rows e.column p c ∧
      mem (addr + 1) = t.divisor ∧ mem (addr + 2) = t.factor ∧ mem (addr + 3) = t.weight

theorem prefixScore_eq_trialSum (mem : ℕ → ℕ) (src u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (xs : List (Entry m × EvenWires)) (hm : PreparedTrial mem src u scramble j p a xs) :
    ColumnScoresRAM.prefixScore mem src xs.length = (xs.map (trialValue u scramble j p a)).sum := by
  rw [ColumnScoresRAM.prefixScore, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_fun_getElem]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hc, hd, hf, hw⟩ := hm i
  simp only [ColumnScoresRAM.contribution, ColumnScoresRAM.replacement, ColumnScoresRAM.quotient,
    trialValue, TrialTerm.value]
  rw [hc, hd, hf, hw, ← List.get_eq_getElem]

theorem Entry.trial_replacement_eq (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires)
    (ht : e.touched j = true) (hc : e.column ∉ e.rows) (hp : p j = none) :
    product e.stage scramble e.rows e.column p c / (e.trial u scramble j p a c).divisor *
      (e.trial u scramble j p a c).factor =
    product e.stage scramble e.rows e.column (Function.update p j (some a)) c := by
  by_cases he : e.column = j
  · simp only [Entry.trial, ite_eq_left he, Nat.div_one, Nat.mul_one]
    apply Finset.prod_congr rfl
    intro r hr
    have hne : r ≠ j := by
      intro hrj
      exact hc ((hrj.trans he.symm) ▸ hr)
    rw [Function.update_of_ne hne]
  · have hj : j ∈ e.rows := by
      simp only [Entry.touched, decide_eq_true_eq] at ht
      exact ht.resolve_left (Ne.symm he)
    simp only [Entry.trial, ite_eq_right he]
    exact (product_replace _ _ _ _ _ _ _ hj hp).symm

private theorem product_fits (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (p : Fin m → Option EvenWires) (c : EvenWires) (hb : e.rows.card ≤ 11440 * u) :
    Fits (scoreWordWidth m u) (product e.stage scramble e.rows e.column p c) := by
  have hd : 2 * den ≤ 2 ^ 56 := by norm_num [den]
  have hpow : (2 * den) ^ e.rows.card ≤ 2 ^ (56 * (11440 * u)) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hd _).trans (Nat.pow_le_pow_right (by omega) hb)
  have hx : 56 * (11440 * u) < scoreWordWidth m u := by unfold scoreWordWidth; omega
  exact ((product_le _ _ _ _ _ _).trans hpow).trans_lt (Nat.pow_lt_pow_right (by decide) hx)

namespace ColumnScoresRAM

private theorem trial_entry_valid {u W : ℕ} (D : Finset (Fin m)) (j : Fin m)
    (i : Fin (trialList (gridSelection u W D) j).length) :
    let e := (trialList (gridSelection u W D) j)[i].1
    e.touched j = true ∧ e.column ∉ e.rows ∧ e.rows.card ≤ 11440 * u := by
  let xs := trialList (gridSelection u W D) j
  have hmem : xs[i] ∈ xs := List.getElem_mem _
  obtain ⟨e, he, hpair⟩ := List.mem_flatMap.mp hmem
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hpair
  have hes : (xs[i]).1 = e := (congrArg Prod.fst hc).symm
  change xs[i].1.touched j = true ∧ xs[i].1.column ∉ xs[i].1.rows ∧ _
  rw [hes]
  obtain ⟨hentry, ht⟩ := List.mem_filter.mp he
  obtain ⟨b, hb, hs⟩ := List.mem_flatMap.mp hentry
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
  have h := (gridSelection_valid D hb).1
  exact ⟨ht, h.2.2 d hd, (Nat.le_add_right ..).trans (block_exponent_le _ _ _ h.2.1)⟩

/-- Arithmetic safety of a trial follows from the width unit and the grid size. -/
theorem trial_fits {u W src wordWidth : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (hw : scoreWordWidth m u ≤ wordWidth)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (hp : p j = none) (mem : ℕ → ℕ) :
    let blocks := gridSelection u W D
    let xs := trialList blocks j
    (∀ i < xs.length, Fits wordWidth (mem (src + 4 * i))) →
    PreparedTrial mem src u scramble j p a xs →
    ColumnScoreMinRAM.FitsTrial wordWidth mem src xs.length := by
  intro blocks xs hptr hm
  have liftFits (v : ℕ) (h : Fits (scoreWordWidth m u) v) : Fits wordWidth v :=
    h.trans_le (Nat.pow_le_pow_right (by decide) hw)
  refine ⟨?_, hptr, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, hd, _, _⟩ := hm ⟨i, hi⟩
    rw [hd]
    exact Entry.trial_divisor_pos ..
  · intro i hi
    obtain ⟨hc, _, _, _⟩ := hm ⟨i, hi⟩
    rw [hc]
    exact liftFits _ (product_fits _ _ _ _ _ (trial_entry_valid D j (u := u) (W := W) ⟨i, hi⟩).2.2)
  · intro i hi
    obtain ⟨hc, hd, hf, _⟩ := hm ⟨i, hi⟩
    obtain ⟨ht, hn, hb⟩ := trial_entry_valid D j (u := u) (W := W) ⟨i, hi⟩
    rw [Rubik.ColumnScoresRAM.replacement, Rubik.ColumnScoresRAM.quotient, hc, hd, hf]
    let ec := xs.get ⟨i, hi⟩
    rw [Entry.trial_replacement_eq ec.1 u scramble j p a ec.2 ht hn hp]
    exact liftFits _ (product_fits _ _ _ _ _ hb)
  · rw [prefixScore_eq_trialSum _ _ _ _ _ _ _ _ hm,
      sum_trialList u scramble blocks (fun b hb => (gridSelection_valid D hb).1) j p a hp]
    exact liftFits _ (incidentScore_fits hu D scramble j _)

/-- Execute one grid trial over the prepared four-word terms. -/
theorem exec_grid_trial {u W src : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (hp : p j = none) (x : Data 11) :
    let blocks := gridSelection u W D
    let xs := trialList blocks j
    let fits := Fits (scoreWordWidth m u)
    x.regs Rubik.ColumnScoresRAM.cursor = 0 →
    x.regs Rubik.ColumnScoresRAM.limit = xs.length →
    x.regs Rubik.ColumnScoresRAM.source = src →
    x.regs Rubik.ColumnScoresRAM.sum = 0 →
    x.regs Rubik.ColumnScoresRAM.one = 1 →
    x.regs Rubik.ColumnScoresRAM.four = 4 →
    fits (src + 4 * xs.length + 4) →
    (∀ i < xs.length, fits (x.mem (src + 4 * i))) →
    PreparedTrial x.mem src u scramble j p a xs →
    ∃ y, ExecWithin (scoreWordWidth m u) Rubik.ColumnScoresRAM.code x y
      (17 * xs.length + 2) ∧ y.mem = x.mem ∧
      y.regs Rubik.ColumnScoresRAM.sum =
        incidentScore u scramble blocks j (Function.update p j (some a)) := by
  intro blocks xs fits hcursor hlimit hsource hzero hone hfour hspace hptr hm
  have hfit := trial_fits (W := W) hu D le_rfl scramble j p a hp x.mem hptr hm
  rw [← sum_trialList u scramble blocks (fun b hb => (gridSelection_valid D hb).1) j p a hp,
    ← prefixScore_eq_trialSum _ _ _ _ _ _ _ _ hm]
  exact Rubik.ColumnScoresRAM.exec x hcursor hlimit hsource hzero hone hfour hspace
    hfit.divPos hfit.pointer hfit.oldValue hfit.newValue hfit.score

private theorem argmin_of_first {A : Type*} [DecidableEq A] (alphabet : List A) (f : A → ℕ)
    (hn : alphabet.Nodup) (j : ℕ) (hj : j < alphabet.length)
    (h : ∀ i (hi : i < alphabet.length), f alphabet[j] ≤ f alphabet[i] ∧
      (f alphabet[j] = f alphabet[i] → j ≤ i)) :
    alphabet.argmin f = some alphabet[j] := by
  apply List.argmin_eq_some_iff.mpr
  refine ⟨List.getElem_mem _, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact (h i hi).1
  · intro a ha hf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    rw [hn.idxOf_getElem j hj, hn.idxOf_getElem i hi]
    exact (h i hi).2 ((h i hi).1.antisymm hf)

set_option maxHeartbeats 400000 in
/-- For one unset depth, run all trials, select the same candidate as the
rational selector, and install its new products in the cache. -/
theorem exec_grid_choice {u W src wordWidth : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (hw : scoreWordWidth m u < wordWidth)
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires)
    (hp : p j = none) (alphabet : List EvenWires) (hn : alphabet.Nodup) (hq : 0 < alphabet.length)
    (x : Data 17) :
    let blocks := gridSelection u W D
    let xs := trialList blocks j
    let n := xs.length
    let q := alphabet.length
    let atTrial (i : ℕ) := src + 4 * n * i
    let reg := x.comap ColumnSelectionRAM.selectBank
    ColumnScoreMinRAM.Registers reg n q →
    reg.regs ColumnScoreMinRAM.index = 0 →
    x.regs ColumnSelectionRAM.source = src →
    reg.regs ColumnScoreMinRAM.cost = 2 ^ scoreWordWidth m u →
    Fits wordWidth (atTrial q + 4) → Fits wordWidth q →
    (∀ i : Fin q, PreparedTrial x.mem (atTrial i.val) u scramble j p alphabet[i] xs) →
    (∀ i < q, ∀ k < n, Fits wordWidth (x.mem (atTrial i + 4 * k))) →
    (∀ i < q, ∀ a < n, ∀ b < n, x.mem (atTrial i + 4 * a) = x.mem (atTrial i + 4 * b) → a = b) →
    (∀ i < q, ∀ a < n,
      x.mem (atTrial i + 4 * a) < atTrial i ∨ atTrial i + 4 * n ≤ x.mem (atTrial i + 4 * a)) →
    ∃ y, ExecWithin wordWidth ColumnSelectionRAM.code x y ((17 * n + 11) * q + 14 * n + 8) ∧
      let rank := y.regs ColumnSelectionRAM.best
      let a := alphabet[rank]?.getD 1
      rank < q ∧ a = choose u scramble blocks j p alphabet ∧
      (∀ i : Fin n,
        let e := (xs.get i).1
        let c := (xs.get i).2
        y.mem (x.mem (atTrial rank + 4 * i.val)) =
          product e.stage scramble e.rows e.column (Function.update p j (some a)) c) ∧
      ∀ addr, (∀ i < n, addr ≠ x.mem (atTrial rank + 4 * i)) → y.mem addr = x.mem addr := by
  intro blocks xs n q atTrial reg hr hindex hsrc hcost hspace hqFits hprep hptr hdis hframe
  let measure := fun a => incidentScore u scramble blocks j (Function.update p j (some a))
  have hscore (i : ℕ) (hi : i < q) : ColumnScoreMinRAM.first x.mem src n i = measure alphabet[i] := by
    unfold ColumnScoreMinRAM.first
    rw [prefixScore_eq_trialSum _ _ _ _ _ _ _ _ (hprep ⟨i, hi⟩)]
    exact sum_trialList u scramble blocks (fun b hb => (gridSelection_valid D hb).1) j p _ hp
  obtain ⟨y, hrun, hj, hmin, hwrite, hkeep⟩ := ColumnSelectionRAM.exec x hr hq hindex hsrc hcost hspace hqFits
    (fun i hi => trial_fits hu D hw.le scramble j p alphabet[i] hp x.mem (hptr i hi) (hprep ⟨i, hi⟩))
    (fun i hi => by rw [hscore i hi]; exact incidentScore_fits hu D scramble j _)
    hdis hframe
  let rank := y.regs ColumnSelectionRAM.best
  have ha : alphabet.argmin measure = some alphabet[rank] := by
    apply argmin_of_first alphabet measure hn rank hj
    intro i hi
    have h := hmin i hi
    change ColumnScoreMinRAM.first x.mem src n rank ≤ ColumnScoreMinRAM.first x.mem src n i ∧
      (ColumnScoreMinRAM.first x.mem src n rank = ColumnScoreMinRAM.first x.mem src n i → rank ≤ i) at h
    rw [hscore rank hj, hscore i hi] at h
    exact h
  refine ⟨y, hrun, hj, ?_, ?_, hkeep⟩
  · change alphabet[rank]?.getD 1 = _
    rw [List.getElem?_eq_getElem hj]
    change alphabet[rank] = (alphabet.argmin measure).getD 1
    rw [ha, Option.getD_some]
  · intro i
    let ec := xs.get i
    have hw := hwrite i.val i.isLt
    obtain ⟨hc, hd, hf, _⟩ := hprep ⟨rank, hj⟩ i
    obtain ⟨ht, hcol, _⟩ := trial_entry_valid D j (u := u) (W := W) i
    rw [ColumnScoresRAM.replacement, ColumnScoresRAM.quotient, hc, hd, hf] at hw
    let selected := alphabet[(⟨rank, hj⟩ : Fin q)]
    have hresult := hw.trans (ec.1.trial_replacement_eq u scramble j p selected ec.2 ht hcol hp)
    change y.mem (x.mem (atTrial rank + 4 * i.val)) =
      product ec.1.stage scramble ec.1.rows ec.1.column
        (Function.update p j (some (alphabet[rank]?.getD 1))) ec.2
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact hresult

end ColumnScoresRAM

end Rubik.Cube.Slotnet61.IntegerScores
