module

public import Rubik.Slotnet61LookaheadDepthPass
public import Rubik.Slotnet61GreedySweep
import all Rubik.Slotnet61GreedySweep
import Mathlib.Tactic

/-! Run the lookahead selector over all depths, retaining just the live
cache and the descriptors for depths that have yet to be processed. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Sweep

open Cslib.WordRAM IntegerScores IntegerScores.DepthHeaders IntegerScores.DepthPass
open IntegerScores.DepthSelection ColumnConditionalExpectation Scores

variable {m : ℕ}

noncomputable def assignmentPrefix (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) (length : ℕ) :
    Fin m → Option EvenWires :=
  ((List.finRange m).take length).foldl (fix alphabet 1 es) (fun _ => none)

@[simp] theorem assignmentPrefix_zero (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) :
    assignmentPrefix es alphabet 0 = fun _ => none := by
  simp [assignmentPrefix]

private theorem assignStep_frame (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) (p : Fin m → Option EvenWires) (j k : Fin m) (hne : k ≠ j) :
    fix alphabet 1 es p j k = p k := by
  unfold fix
  split <;> simp [Function.update_of_ne hne]

theorem assignmentPrefix_unset (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) {length : ℕ} (j : Fin m) (hj : length ≤ j.val) :
    assignmentPrefix es alphabet length j = none := by
  have hn : j ∉ (List.finRange m).take length := by
    intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    have hlen := List.length_take_le length (List.finRange m)
    have he' : i = j.val := by
      rw [List.getElem_take] at he
      simpa [List.finRange] using congrArg Fin.val he
    omega
  unfold assignmentPrefix
  let ds := (List.finRange m).take length
  have h (ds : List (Fin m)) (p : Fin m → Option EvenWires) (hj : j ∉ ds) :
      (ds.foldl (fix alphabet 1 es) p) j = p j := by
    induction ds generalizing p with
    | nil => rfl
    | cons k ks ih =>
      have hn : j ≠ k := fun he => hj (by simp [he])
      have hm : j ∉ ks := fun h => hj (List.mem_cons_of_mem _ h)
      rw [List.foldl_cons, ih _ hm, assignStep_frame es alphabet p k j hn]
  exact h ds (fun _ => none) hn

theorem assignmentPrefix_succ (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) (j : Fin m) :
    let p := assignmentPrefix es alphabet j.val
    assignmentPrefix es alphabet (j.val + 1) =
      Function.update p j (some (bestChoice alphabet 1 es p j)) := by
  have hi : j.val < (List.finRange m).length := by simpa only [List.length_finRange] using j.isLt
  have htake : (List.finRange m).take (j.val + 1) = (List.finRange m).take j.val ++ [j] := by
    rw [List.take_add, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
    simp [List.finRange]
  have hz := assignmentPrefix_unset es alphabet j le_rfl
  dsimp only [assignmentPrefix] at hz
  unfold assignmentPrefix
  simp only [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, fix]
  rw [hz]
  rfl

theorem assignmentPrefix_complete (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) (j : Fin m) :
    (assignmentPrefix es alphabet m j).getD 1 =
      ColumnConditionalExpectation.assignment alphabet 1 es (List.finRange m) j := by
  simp only [assignmentPrefix, ← List.length_finRange (n := m), List.take_length]
  rfl

theorem assignmentPrefix_some (es : List (Event (Fin m) EvenWires)) (alphabet : List EvenWires) (k : Fin m) :
    assignmentPrefix es alphabet m k = some (ColumnConditionalExpectation.assignment alphabet 1 es (List.finRange m) k) := by
  have h (n : ℕ) (hn : n ≤ m) (hk : k.val < n) :
      ∃ a, assignmentPrefix es alphabet n k = some a := by
    induction n with
    | zero => omega
    | succ n ih =>
      let j : Fin m := ⟨n, by omega⟩
      rw [show n + 1 = j.val + 1 from rfl, assignmentPrefix_succ]
      by_cases he : k = j
      · rw [he]
        exact ⟨_, Function.update_self ..⟩
      · rw [Function.update_of_ne he]
        have hj : k.val ≠ n := fun h => he (Fin.ext h)
        exact ih (by omega) (by omega)
  obtain ⟨a, ha⟩ := h m le_rfl k.isLt
  have hk := assignmentPrefix_complete es alphabet k
  rw [ha, Option.getD_some] at hk
  rw [ha, hk]

def StaticWords (l : Layout m) (blocks : List (SelectionBlock m)) (mem : ℕ → ℕ)
    (u : ℕ) (policy : RoutingPolicy) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters) (j : Fin m) : Prop :=
  ∀ i : Fin letters, ∀ k : Fin (termCount blocks j),
    let ec := (trialList blocks j).get k
    let t := Scores.trial ec.1 policy u scramble j (fun _ => none) (rank.symm i) ec.2
    let p := l.termPtr blocks j i k.val
    let s := l.selectorPtr blocks j i k.val
    mem p = l.cache ec ∧ mem (p + 1) = t.divisor ∧ mem (p + 2) = t.factor ∧
      mem (p + 3) = Scores.weight u ec.1.rows.card (blockLimit ec.1.stage u) ∧
      mem s = l.choiceFor j ec.1 i ∧ mem (s + 1) = (rank ec.2).val

structure Memory (l : Layout m) (blocks : List (SelectionBlock m)) (mem : ℕ → ℕ)
    (u : ℕ) (policy : RoutingPolicy) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters)
    (done : ℕ) (assign : Fin m → Option EvenWires) : Prop where
  header : ∀ j : Fin m, mem (l.header + 3 * j.val) = l.terms j ∧
    mem (l.header + 3 * j.val + 1) = l.selectors j ∧ mem (l.header + 3 * j.val + 2) = termCount blocks j
  fixed : ∀ i : Fin letters, mem (l.fixedRanks + i.val) = i.val
  ranks : ∀ j : Fin m, mem (l.ranks + j.val) = choiceCode rank (assign j)
  cache : CacheProducts mem l.cache policy scramble blocks assign
  static : ∀ j : Fin m, done ≤ j.val → StaticWords l blocks mem u policy scramble rank j

theorem initialMemory (l : Layout m) (blocks : List (SelectionBlock m)) (mem : ℕ → ℕ)
    (u : ℕ) (policy : RoutingPolicy) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters)
    (hheader : ∀ j : Fin m, mem (l.header + 3 * j.val) = l.terms j ∧
      mem (l.header + 3 * j.val + 1) = l.selectors j ∧
      mem (l.header + 3 * j.val + 2) = termCount blocks j)
    (hfixed : ∀ i : Fin letters, mem (l.fixedRanks + i.val) = i.val)
    (hrank : ∀ j : Fin m, mem (l.ranks + j.val) = letters)
    (hcache : CacheProducts mem l.cache policy scramble blocks (fun _ => none))
    (hstat : ∀ j : Fin m, StaticWords l blocks mem u policy scramble rank j) :
    Memory l blocks mem u policy scramble rank 0 (fun _ => none) := by
  refine ⟨hheader, hfixed, hrank, hcache, ?_⟩
  exact fun j _ => hstat j

private theorem staticTrial {l : Layout m} {bs : List (SelectionBlock m)} {mem : ℕ → ℕ}
    {u : ℕ} {policy : RoutingPolicy} {scramble : List (Move m)} {rank : EvenWires ≃ Fin letters} {done : ℕ}
    {assign : Fin m → Option EvenWires} (h : Memory l bs mem u policy scramble rank done assign)
    (j : Fin m) (hj : done ≤ j.val) (i : Fin letters) :
    ∀ k : Fin (termCount bs j),
      let (e, c) := (trialList bs j).get k
      StaticRecord mem (l.termPtr bs j i k.val) (l.selectorPtr bs j i k.val)
        e policy u scramble j assign (rank.symm i) c rank := by
  intro k
  let ec := (trialList bs j).get k
  obtain ⟨hp, hd, hf, hw, hs, hc⟩ := h.static j hj i k
  refine ⟨?_, ?_, ?_, hw, ?_, hc⟩
  · change mem (mem (l.termPtr bs j i k.val)) = _
    rw [hp]
    exact h.cache ec.1 (get_trial_entry bs j k) ec.2
  · change mem (l.termPtr bs j i k.val + 1) = (Scores.trial ec.1 policy u scramble j assign (rank.symm i) ec.2).divisor
    rw [hd]
    simp only [Scores.trial]
    split <;> rfl
  · change mem (l.termPtr bs j i k.val + 2) = (Scores.trial ec.1 policy u scramble j assign (rank.symm i) ec.2).factor
    rw [hf]
    simp only [Scores.trial]
    split <;> rfl
  · change mem (mem (l.selectorPtr bs j i k.val)) = _
    rw [hs]
    change mem (l.choiceFor j ec.1 i) = choiceCode rank (ec.1.columnForTrial j assign (rank.symm i))
    by_cases hh : ec.1.column = j
    · simpa only [Layout.choiceFor, Entry.columnForTrial, ite_eq_left hh, choiceCode,
        Option.elim_some, Equiv.apply_symm_apply] using h.fixed i
    · simpa only [Layout.choiceFor, Entry.columnForTrial, ite_eq_right hh] using h.ranks ec.1.column

/-- Perform one update while preserving the representation needed by the
future depths. The static buffer of the current depth is now expendable. -/
private theorem sweep_step {u W width : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (policy : RoutingPolicy) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters)
    (l : Layout m) (hvalid : l.Valid (blocks u W D) width)
    (hwidth : Scores.wordWidth m u ≤ width) (j : Fin m) (x : Data 46) :
    let bs := blocks u W D
    let es := (events u W D).map fun e => e.event policy u scramble
    let alphabet := alphabetList rank
    let assign := assignmentPrefix es alphabet j.val
    Registers x l.header l.ranks letters (Scores.ceiling m u) →
    x.regs cursor = j.val →
    Memory l bs x.mem u policy scramble rank j.val assign →
    ∃ y, ExecWithin width DepthPass.step x y (budget m - 2) ∧
      Registers y l.header l.ranks letters (Scores.ceiling m u) ∧
      y.regs cursor = j.val + 1 ∧ y.regs limit = x.regs limit ∧
      Memory l bs y.mem u policy scramble rank (j.val + 1)
        (assignmentPrefix es alphabet (j.val + 1)) ∧
      ∀ a < l.header, y.mem a = x.mem a := by
  intro bs es alphabet assign hr hc hm
  let n := termCount bs j
  let src := l.terms j
  let sel := l.selectors j
  let store := l.ranks + j.val
  have hs := hvalid.selectorsBelow j j
  have hcacheBelow (e : Entry m × EvenWires) : l.cache e < src :=
    (hvalid.cacheBelow j e).trans_le (by omega)
  have hstoreBelow (e : Entry m × EvenWires) : store < l.cache e := by
    have hrank := hvalid.ranksBelow
    have hfixed := hvalid.fixedBelow e
    have hj := j.isLt
    change l.ranks + j.val < l.cache e
    omega
  have hmemoSel (t : ℕ) (ht : t < n * letters) : x.mem (sel + 2 * t) < src := by
    obtain ⟨i, k, rfl⟩ := term_index_split ht
    have he : sel + 2 * (n * i.val + k.val) = l.selectorPtr bs j i k.val := by
      unfold Layout.selectorPtr DepthSelection.selectorBase
      dsimp [sel, n]
      ring
    rw [he, (hm.static j le_rfl i k).2.2.2.2.1]
    exact (l.choiceFor_lt hvalid j _ i).trans_le (by omega)
  have hmemoTerm (t : ℕ) (ht : t < n * letters) :
      x.mem (src + 4 * t) < src ∧ x.mem (src + 4 * t) ≠ store := by
    obtain ⟨i, k, rfl⟩ := term_index_split ht
    have he : src + 4 * (n * i.val + k.val) = l.termPtr bs j i k.val := by
      unfold Layout.termPtr DepthSelection.termBase
      dsimp [src, n]
      ring
    rw [he, (hm.static j le_rfl i k).1]
    exact ⟨hcacheBelow _, (hstoreBelow _).ne'⟩
  have hd (i : ℕ) (hi : i < letters) (a : ℕ) (ha : a < n) (b : ℕ) (hb : b < n)
        (he : x.mem (DepthSelection.termBase src n i + 4 * a) =
          x.mem (DepthSelection.termBase src n i + 4 * b)) : a = b := by
    have h₀ := (hm.static j le_rfl ⟨i, hi⟩ ⟨a, ha⟩).1
    have h₁ := (hm.static j le_rfl ⟨i, hi⟩ ⟨b, hb⟩).1
    change x.mem (l.termPtr bs j ⟨i, hi⟩ a) = x.mem (l.termPtr bs j ⟨i, hi⟩ b) at he
    rw [h₀, h₁] at he
    have hnd : (trialList bs j).Nodup :=
      ((gridEntries_nodupFor selectionStages (fun i => blockWidth i u)
        (fun i => width_positive i hu) selectionStages_nodup D).filter _).product (Finset.nodup_toList _)
    have hk := hvalid.cacheDistinct (get_trial_entry bs j ⟨a, ha⟩) (get_trial_entry bs j ⟨b, hb⟩) he
    exact congrArg Fin.val (get_trial_injective j hnd hk)
  obtain ⟨h₀, h₁, h₂⟩ := hm.header j
  obtain ⟨y, hy, hyRegs, hyCur, hyLim, i, hyRank, hyChoice, hyProd, hyFrame⟩ :=
    exec_step (head := l.header) (choices := l.ranks) (src := src) (sel := sel) hu D hwidth policy scramble j assign (assignmentPrefix_unset es alphabet j le_rfl)
      rank x hr hc h₀ h₁ h₂
      (hvalid.headerFit.of_le (by have := j.isLt; omega))
      (hvalid.rankFit.of_le (by have := j.isLt; omega))
      (hvalid.rankFit.of_le (by have := j.isLt; omega))
      (hvalid.countFit j) (hvalid.strideFit j) hs (hvalid.termFit j) hvalid.alphabetFit
      (staticTrial hm j le_rfl) hmemoSel hmemoTerm hd
  have hupdate : assignmentPrefix es alphabet (j.val + 1) =
      Function.update assign j (some (rank.symm i)) := by
    rw [assignmentPrefix_succ, ← hyChoice]
  have frame (a : ℕ) (hrank : a ≠ store)
      (hc : ∀ k : Fin n, a ≠ l.cache ((trialList bs j).get k))
      (hw : ∀ t < n * letters, a ≠ src + 4 * t + 3) : y.mem a = x.mem a := by
    apply hyFrame a hrank _ hw
    intro k hk
    change a ≠ x.mem (l.termPtr bs j i k)
    rw [(hm.static j le_rfl i ⟨k, hk⟩).1]
    exact hc ⟨k, hk⟩
  have hlow (a : ℕ) (ha : a < l.fixedRanks + letters) (hd : a ≠ store) : y.mem a = x.mem a := by
    have hfixed := hvalid.fixedBelowSelectors j
    apply frame a hd
    · intro k
      exact (ha.trans_le (hvalid.fixedBelow _)).ne
    · intro t ht
      omega
  have hnew : Memory l bs y.mem u policy scramble rank (j.val + 1)
      (Function.update assign j (some (rank.symm i))) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hk := k.isLt
      have h₀ := hvalid.headersBelow
      have h₁ := hvalid.ranksBelow
      have hh (t : ℕ) (ht : t ≤ 2) : y.mem (l.header + 3 * k.val + t) =
          x.mem (l.header + 3 * k.val + t) := by
        apply hlow
        · omega
        · dsimp [store]
          omega
      have hzero : y.mem (l.header + 3 * k.val) = x.mem (l.header + 3 * k.val) := hh 0 (by decide)
      rw [hzero, hh 1 (by decide), hh 2 (by decide)]
      exact hm.header k
    · intro a
      rw [hlow _ (by have := a.isLt; omega) (by dsimp [store]; have := j.isLt; have := hvalid.ranksBelow; omega)]
      exact hm.fixed a
    · intro k
      by_cases he : k = j
      · subst k
        rw [Function.update_self, choiceCode, Option.elim_some, Equiv.apply_symm_apply]
        exact hyRank
      · have hne : l.ranks + k.val ≠ store := by
          intro heq
          apply he
          apply Fin.ext
          dsimp [store] at heq
          omega
        have hk := k.isLt
        have hbound := hvalid.ranksBelow
        rw [hlow _ (by omega) hne, Function.update_of_ne he]
        exact hm.ranks k
    · apply cacheProducts_update x.mem y.mem l.cache policy scramble bs hvalid.cacheDistinct assign j _ hm.cache
      · intro k
        have hw := hyProd k
        change y.mem (x.mem (l.termPtr bs j i k.val)) = _ at hw
        rw [(hm.static j le_rfl i k).1] at hw
        exact hw
      · intro e he c hc
        exact frame _ (hstoreBelow (e, c)).ne' hc (fun _ _ => by
          have hh := hcacheBelow (e, c)
          omega)
    · intro k hk i' t
      have h₀ := l.termPtr_interval bs k i' t
      have h₁ := l.selectorPtr_interval bs k i' t
      have hnext := hvalid.termsInOrder j k (show j.val < k.val by omega)
      change src + 4 * (n * letters) ≤ l.terms k at hnext
      have hsel := hvalid.selectorsBelow k j
      change l.selectors k + 2 * (termCount bs k * letters) ≤ src at hsel
      have hfixed := hvalid.fixedBelowSelectors k
      have hrank := hvalid.ranksBelow
      have hlt := j.isLt
      have hP (v : ℕ) : y.mem (l.termPtr bs k i' t.val + v) =
          x.mem (l.termPtr bs k i' t.val + v) := by
        apply frame
        · have hfixed' := hvalid.fixedBelowSelectors j
          dsimp [store, src] at *
          omega
        · intro a
          have hbelow := hvalid.cacheBelow k ((trialList bs j).get a)
          have hlimit := hvalid.selectorsBelow k k
          omega
        · intro a ha
          omega
      have hS (v : ℕ) (hv : v ≤ 1) : y.mem (l.selectorPtr bs k i' t.val + v) =
          x.mem (l.selectorPtr bs k i' t.val + v) := by
        apply frame
        · dsimp [store]
          omega
        · intro a
          have hb := hvalid.cacheBelow k ((trialList bs j).get a)
          omega
        · intro a ha
          omega
      obtain ⟨hptr, hdiv, hfac, hweight, hchosen, hcol⟩ := hm.static k (by omega) i' t
      have hp := hP 0
      have hsel := hS 0 (by decide)
      simp only [Nat.add_zero] at hp hsel
      exact ⟨hp.trans hptr, (hP 1).trans hdiv, (hP 2).trans hfac,
        (hP 3).trans hweight, hsel.trans hchosen, (hS 1 (by decide)).trans hcol⟩
  refine ⟨y, hy, hyRegs, hyCur, hyLim, hupdate.symm ▸ hnew, ?_⟩
  intro a ha
  have hb := hvalid.headersBelow
  have hr := hvalid.ranksBelow
  apply hlow a (by omega)
  dsimp [store]
  omega

/-- From the installed headers, columns, and initial products, run the
greedy pass in quadratic time and store the ranks of its choices. -/
theorem exec {u W width : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (policy : RoutingPolicy) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters)
    (l : Layout m) (hvalid : l.Valid (blocks u W D) width)
    (hwidth : Scores.wordWidth m u ≤ width) (x : Data 46)
    (hr : Registers x l.header l.ranks letters (Scores.ceiling m u))
    (hc : x.regs cursor = 0) (hl : x.regs limit = m) :
    let bs := blocks u W D
    let es := (events u W D).map fun e => e.event policy u scramble
    let alphabet := alphabetList rank
    Memory l bs x.mem u policy scramble rank 0 (fun _ => none) →
    ∃ y, ExecWithin width DepthPass.code x y (budget m * m + 2) ∧
      Memory l bs y.mem u policy scramble rank m (assignmentPrefix es alphabet m) ∧
      (∀ j : Fin m, y.mem (l.ranks + j.val) = (rank (Selection.chooseRows policy u scramble (events u W D) alphabet j)).val) ∧
      ∀ a < l.header, y.mem a = x.mem a := by
  intro bs es alphabet hm
  let P (j : ℕ) (y : Data 46) : Prop :=
    Registers y l.header l.ranks letters (Scores.ceiling m u) ∧ y.regs limit = m ∧
    Memory l bs y.mem u policy scramble rank j (assignmentPrefix es alphabet j) ∧
    ∀ a < l.header, y.mem a = x.mem a
  have hbody (y : Data 46) (hy : P (y.regs cursor) y) (hj : y.regs cursor < m) :
      ∃ z, ExecWithin width DepthPass.step y z (budget m - 2) ∧
        P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    let j : Fin m := ⟨y.regs cursor, hj⟩
    obtain ⟨z, hz, hzRegs, hzCur, hzLim, hf', hmem⟩ :=
      sweep_step hu D policy scramble rank l hvalid hwidth j y hy.1 rfl hy.2.2.1
    exact ⟨z, hz, ⟨hzRegs, hzLim.trans hy.2.1, hf', fun a ha => (hmem a ha).trans (hy.2.2.2 a ha)⟩, hzCur⟩
  have hx : P (x.regs cursor) x := by
    refine ⟨hr, hl, ?_, fun _ _ => rfl⟩
    simpa only [hc, assignmentPrefix_zero] using hm
  obtain ⟨y, hy, hp, _⟩ := ExecWithin.loop_count P (fun _ h => h.2.1) hbody (by omega) hx
  have h₂ : 2 ≤ budget m := by unfold budget; omega
  refine ⟨y, by simpa [DepthPass.code, hc, Nat.sub_add_cancel h₂, Nat.mul_comm] using hy, hp.2.2.1, ?_, hp.2.2.2⟩
  intro j
  rw [hp.2.2.1.ranks j, assignmentPrefix_some, choiceCode, Option.elim_some]
  rfl

end Rubik.Cube.Slotnet61.Lookahead.Sweep
