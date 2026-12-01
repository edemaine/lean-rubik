module

public import Rubik.Slotnet61DepthPass
import Mathlib.Tactic

/-! Verify the full greedy pass from its installed static factor records.
Only the ranks, products, and current trial weights change during the pass. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthPass

open Cslib.WordRAM DepthHeaders

variable {m : ℕ}

structure Layout (m : ℕ) where
  header : ℕ
  ranks : ℕ
  fixedRanks : ℕ
  terms : Fin m → ℕ
  selectors : Fin m → ℕ
  cache : Entry m × EvenWires → ℕ

noncomputable def termCount (blocks : List (SelectionBlock m)) (j : Fin m) : ℕ :=
  (trialList blocks j).length

def Layout.choiceFor (l : Layout m) (j : Fin m) (e : Entry m) (i : Fin letters) : ℕ :=
  if e.column = j then l.fixedRanks + i.val else l.ranks + e.column.val

noncomputable def Layout.termPtr (l : Layout m) (blocks : List (SelectionBlock m)) (j : Fin m)
    (i : Fin letters) (k : ℕ) : ℕ :=
  DepthSelection.termBase (l.terms j) (termCount blocks j) i.val + 4 * k

noncomputable def Layout.selectorPtr (l : Layout m) (blocks : List (SelectionBlock m)) (j : Fin m)
    (i : Fin letters) (k : ℕ) : ℕ :=
  DepthSelection.selectorBase (l.selectors j) (termCount blocks j) i.val + 2 * k

structure Layout.Valid (l : Layout m) (blocks : List (SelectionBlock m)) (width : ℕ) : Prop where
  headersBelow : l.header + 3 * m ≤ l.ranks
  ranksBelow : l.ranks + m ≤ l.fixedRanks
  fixedBelow : ∀ ec, l.fixedRanks + letters ≤ l.cache ec
  cacheBelow : ∀ j ec, l.cache ec < l.selectors j
  fixedBelowSelectors : ∀ j, l.fixedRanks + letters ≤ l.selectors j
  selectorsBelow : ∀ j k, l.selectors j + 2 * (termCount blocks j * letters) ≤ l.terms k
  termsInOrder : ∀ j k : Fin m, j < k → l.terms j + 4 * (termCount blocks j * letters) ≤ l.terms k
  cacheDistinct : CacheDistinct blocks l.cache
  headerFit : Fits width (l.header + 3 * m)
  rankFit : Fits width (l.ranks + m)
  countFit : ∀ j, Fits width (termCount blocks j * letters)
  strideFit : ∀ j, Fits width (4 * termCount blocks j)
  termFit : ∀ j, Fits width (DepthSelection.termBase (l.terms j) (termCount blocks j) letters + 4)
  alphabetFit : Fits width letters

def Layout.StaticWords (l : Layout m) (blocks : List (SelectionBlock m)) (mem : ℕ → ℕ)
    (u : ℕ) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters) (j : Fin m) : Prop :=
  ∀ i : Fin letters, ∀ k : Fin (termCount blocks j),
    let ec := (trialList blocks j).get k
    let t := ec.1.trial u scramble j (fun _ => none) (rank.symm i) ec.2
    let p := l.termPtr blocks j i k.val
    let s := l.selectorPtr blocks j i k.val
    mem p = l.cache ec ∧ mem (p + 1) = t.divisor ∧ mem (p + 2) = t.factor ∧
      mem (p + 3) = weight (11440 * u) ec.1.rows.card (substripLimit ec.1.stage u) ∧
      mem s = l.choiceFor j ec.1 i ∧ mem (s + 1) = (rank ec.2).val

structure Layout.Memory (l : Layout m) (blocks : List (SelectionBlock m)) (mem : ℕ → ℕ)
    (u : ℕ) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters)
    (done : ℕ) (assign : Fin m → Option EvenWires) : Prop where
  header : ∀ j : Fin m, mem (l.header + 3 * j.val) = l.terms j ∧
    mem (l.header + 3 * j.val + 1) = l.selectors j ∧ mem (l.header + 3 * j.val + 2) = termCount blocks j
  fixed : ∀ i : Fin letters, mem (l.fixedRanks + i.val) = i.val
  ranks : ∀ j : Fin m, mem (l.ranks + j.val) = choiceCode rank (assign j)
  cache : CacheProducts mem l.cache scramble blocks assign
  static : ∀ j : Fin m, done ≤ j.val → l.StaticWords blocks mem u scramble rank j

theorem Layout.initialMemory (l : Layout m) (blocks : List (SelectionBlock m)) (mem : ℕ → ℕ)
    (u : ℕ) (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters)
    (hheader : ∀ j : Fin m, mem (l.header + 3 * j.val) = l.terms j ∧
      mem (l.header + 3 * j.val + 1) = l.selectors j ∧
      mem (l.header + 3 * j.val + 2) = termCount blocks j)
    (hfixed : ∀ i : Fin letters, mem (l.fixedRanks + i.val) = i.val)
    (hrank : ∀ j : Fin m, mem (l.ranks + j.val) = letters)
    (hcache : CacheProducts mem l.cache scramble blocks (fun _ => none))
    (hstat : ∀ j : Fin m, l.StaticWords blocks mem u scramble rank j) :
    l.Memory blocks mem u scramble rank 0 (fun _ => none) := by
  refine ⟨hheader, hfixed, hrank, hcache, ?_⟩
  exact fun j _ => hstat j

private theorem Layout.staticTrial {l : Layout m} {bs : List (SelectionBlock m)} {mem : ℕ → ℕ}
    {u : ℕ} {scramble : List (Move m)} {rank : EvenWires ≃ Fin letters} {done : ℕ}
    {assign : Fin m → Option EvenWires} (h : l.Memory bs mem u scramble rank done assign)
    (j : Fin m) (hj : done ≤ j.val) (i : Fin letters) :
    StaticTrial mem (DepthSelection.termBase (l.terms j) (termCount bs j) i.val)
      (DepthSelection.selectorBase (l.selectors j) (termCount bs j) i.val)
      u scramble j assign (rank.symm i) rank (trialList bs j) := by
  intro k
  let ec := (trialList bs j).get k
  obtain ⟨hp, hd, hf, hw, hs, hc⟩ := h.static j hj i k
  refine ⟨?_, ?_, ?_, hw, ?_, hc⟩
  · change mem (mem (l.termPtr bs j i k.val)) = _
    rw [hp]
    exact h.cache ec.1 (get_trial_entry bs j k) ec.2
  · change mem (l.termPtr bs j i k.val + 1) = (ec.1.trial u scramble j assign (rank.symm i) ec.2).divisor
    rw [hd]
    simp only [Entry.trial]
    split <;> rfl
  · change mem (l.termPtr bs j i k.val + 2) = (ec.1.trial u scramble j assign (rank.symm i) ec.2).factor
    rw [hf]
    simp only [Entry.trial]
    split <;> rfl
  · change mem (mem (l.selectorPtr bs j i k.val)) = _
    rw [hs]
    change mem (l.choiceFor j ec.1 i) = choiceCode rank (ec.1.columnForTrial j assign (rank.symm i))
    by_cases hh : ec.1.column = j
    · simpa only [Layout.choiceFor, Entry.columnForTrial, ite_eq_left hh, choiceCode,
        Option.elim_some, Equiv.apply_symm_apply] using h.fixed i
    · simpa only [Layout.choiceFor, Entry.columnForTrial, ite_eq_right hh] using h.ranks ec.1.column

private theorem term_index_lt {n i k : ℕ} (hi : i < letters) (hk : k < n) :
    n * i + k < n * letters := by
  calc
    _ < n * (i + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hi

private theorem term_index_split {n t : ℕ} (ht : t < n * letters) :
    ∃ i : Fin letters, ∃ k : Fin n, t = n * i.val + k.val := by
  have hn : 0 < n := by by_contra! hn; rw [show n = 0 by omega] at ht; simp at ht
  exact ⟨⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using ht)⟩,
    ⟨t % n, Nat.mod_lt _ hn⟩, (Nat.div_add_mod ..).symm⟩

private theorem Layout.termPtr_interval (l : Layout m) (bs : List (SelectionBlock m))
    (j : Fin m) (i : Fin letters) (k : Fin (termCount bs j)) :
    l.terms j ≤ l.termPtr bs j i k.val ∧
      l.termPtr bs j i k.val + 3 < l.terms j + 4 * (termCount bs j * letters) := by
  have he : l.termPtr bs j i k.val = l.terms j + 4 * (termCount bs j * i.val + k.val) := by
    unfold Layout.termPtr DepthSelection.termBase
    ring
  rw [he]
  have h := term_index_lt i.isLt k.isLt
  omega

private theorem Layout.selectorPtr_interval (l : Layout m) (bs : List (SelectionBlock m))
    (j : Fin m) (i : Fin letters) (k : Fin (termCount bs j)) :
    l.selectors j ≤ l.selectorPtr bs j i k.val ∧
      l.selectorPtr bs j i k.val + 1 < l.selectors j + 2 * (termCount bs j * letters) := by
  have he : l.selectorPtr bs j i k.val = l.selectors j + 2 * (termCount bs j * i.val + k.val) := by
    unfold Layout.selectorPtr DepthSelection.selectorBase
    ring
  rw [he]
  have h := term_index_lt i.isLt k.isLt
  omega

theorem Layout.choiceFor_lt {l : Layout m} {bs : List (SelectionBlock m)} {width : ℕ}
    (h : l.Valid bs width) (j : Fin m) (e : Entry m) (i : Fin letters) :
    l.choiceFor j e i < l.selectors j := by
  have hf := h.fixedBelowSelectors j
  unfold Layout.choiceFor
  split
  · have := i.isLt
    omega
  · have hi := e.column.isLt
    have hb := h.ranksBelow
    omega

private theorem get_trial_injective {bs : List (SelectionBlock m)} (j : Fin m)
    (hn : (trialList bs j).Nodup) : Function.Injective (trialList bs j).get :=
  fun _ _ h => hn.get_inj_iff.mp h


private theorem letterWeight_le {A : Type*} [DecidableEq A] {q w : ℕ} (hq : 0 < q)
    (p : Option A) (c : A) : letterWeight q w p c ≤ w * q := by
  cases p with
  | none => exact Nat.le_mul_of_pos_right _ hq
  | some a =>
    by_cases h : c = a <;> simp [letterWeight, h]

private theorem weight_fits (e : Entry m) (u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a c : EvenWires)
    (he : e.rows.card + substripLimit e.stage u ≤ 11440 * u) :
    Fits (scoreWordWidth m u) (e.trial u scramble j p a c).weight := by
  let B := 11440 * u
  let w := weight B e.rows.card (substripLimit e.stage u)
  let L := (m + 1).log2 + 1
  have hq : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  have hw : (e.trial u scramble j p a c).weight ≤ w * letters := by
    unfold Entry.trial
    split
    · exact letterWeight_le hq (some a) c
    · exact letterWeight_le hq (p e.column) c
  have hpow : 0 < (2 * den) ^ e.rows.card := pow_pos (by have := den_pos; omega) _
  have hwq : w * letters ≤ e.rows.card * letters * (2 * den) ^ B := by
    apply Nat.le_trans _ (weight_pow_le B e.rows.card (substripLimit e.stage u) he)
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hpow
  have hd : 2 * den ≤ 2 ^ 56 := by norm_num [den]
  have hm : m + 1 < 2 ^ L := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have ha : letters ≤ 2 ^ 84 := by norm_num [letters]
  have hcard : e.rows.card ≤ 2 ^ L :=
    (Finset.card_le_univ e.rows).trans (by simpa only [Fintype.card_fin] using (show m ≤ 2 ^ L by omega))
  apply (hw.trans (hwq.trans (Nat.mul_le_mul (Nat.mul_le_mul hcard ha) (Nat.pow_le_pow_left hd _)))).trans_lt
  rw [← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold scoreWordWidth
  dsimp only [B, L]
  omega

/-- Perform one update while preserving the representation needed by the
future depths. The static buffer of the current depth is now expendable. -/
private theorem sweep_step {u W width : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters) (alphabet : List EvenWires)
    (haLen : alphabet.length = letters) (haN : alphabet.Nodup)
    (hget : ∀ i : Fin alphabet.length, alphabet.get i = rank.symm (i.cast haLen))
    (l : Layout m) (hvalid : l.Valid (gridSelection u W D) width)
    (hwidth : scoreWordWidth m u < width) (j : Fin m) (x : Data 46) :
    let bs := gridSelection u W D
    let assign := assignmentPrefix u scramble bs alphabet j.val
    Registers x l.header l.ranks letters (2 ^ scoreWordWidth m u) →
    x.regs cursor = j.val →
    l.Memory bs x.mem u scramble rank j.val assign →
    ∃ y, ExecWithin width step x y (budget m - 2) ∧
      Registers y l.header l.ranks letters (2 ^ scoreWordWidth m u) ∧
      y.regs cursor = j.val + 1 ∧ y.regs limit = x.regs limit ∧
      l.Memory bs y.mem u scramble rank (j.val + 1)
        (assignmentPrefix u scramble bs alphabet (j.val + 1)) ∧
      ∀ a < l.header, y.mem a = x.mem a := by
  intro bs assign hr hc hm
  let n := termCount bs j
  have hf (i : Fin letters) (k : Fin n) :
      let ec := (trialList bs j).get k
      Fits width (ec.1.trial u scramble j assign (rank.symm i) ec.2).weight := by
    let ec := (trialList bs j).get k
    have he := entry_exponent u bs (fun b hb => (gridSelection_valid D hb).1) ec.1 (get_trial_entry bs j k)
    exact (weight_fits ec.1 u scramble j assign (rank.symm i) ec.2 he).mono hwidth.le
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
      ((gridEntries_nodup hu D).filter _).product (Finset.nodup_toList _)
    have hk := hvalid.cacheDistinct (get_trial_entry bs j ⟨a, ha⟩) (get_trial_entry bs j ⟨b, hb⟩) he
    exact congrArg Fin.val (get_trial_injective j hnd hk)
  obtain ⟨h₀, h₁, h₂⟩ := hm.header j
  obtain ⟨y, hy, hyRegs, hyCur, hyLim, i, hyRank, hyChoice, hyProd, hyFrame⟩ :=
    exec_step (head := l.header) (choices := l.ranks) (src := src) (sel := sel) hu D hwidth scramble j assign (assignmentPrefix_unset u scramble bs alphabet j le_rfl)
      rank alphabet haLen haN hget x hr hc h₀ h₁ h₂
      (hvalid.headerFit.of_le (by have := j.isLt; omega))
      (hvalid.rankFit.of_le (by have := j.isLt; omega))
      (hvalid.rankFit.of_le (by have := j.isLt; omega))
      (hvalid.countFit j) (hvalid.strideFit j) hs (hvalid.termFit j) hvalid.alphabetFit
      (Layout.staticTrial hm j le_rfl) hmemoSel hmemoTerm hf hd
  have hupdate : assignmentPrefix u scramble bs alphabet (j.val + 1) =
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
  have hnew : l.Memory bs y.mem u scramble rank (j.val + 1)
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
    · apply cacheProducts_update x.mem y.mem l.cache scramble bs hvalid.cacheDistinct assign j _ hm.cache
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
    (scramble : List (Move m)) (rank : EvenWires ≃ Fin letters) (alphabet : List EvenWires)
    (haLen : alphabet.length = letters) (haN : alphabet.Nodup)
    (hget : ∀ i : Fin alphabet.length, alphabet.get i = rank.symm (i.cast haLen))
    (l : Layout m) (hvalid : l.Valid (gridSelection u W D) width)
    (hwidth : scoreWordWidth m u < width) (x : Data 46)
    (hr : Registers x l.header l.ranks letters (2 ^ scoreWordWidth m u))
    (hc : x.regs cursor = 0) (hl : x.regs limit = m) :
    let bs := gridSelection u W D
    l.Memory bs x.mem u scramble rank 0 (fun _ => none) →
    ∃ y, ExecWithin width code x y (budget m * m + 2) ∧
      l.Memory bs y.mem u scramble rank m (assignmentPrefix u scramble bs alphabet m) ∧
      (∀ j : Fin m, y.mem (l.ranks + j.val) = (rank (assignment u scramble bs alphabet j)).val) ∧
      ∀ a < l.header, y.mem a = x.mem a := by
  intro bs hm
  let P (j : ℕ) (y : Data 46) : Prop :=
    Registers y l.header l.ranks letters (2 ^ scoreWordWidth m u) ∧ y.regs limit = m ∧
    l.Memory bs y.mem u scramble rank j (assignmentPrefix u scramble bs alphabet j) ∧
    ∀ a < l.header, y.mem a = x.mem a
  have hbody (y : Data 46) (hy : P (y.regs cursor) y) (hj : y.regs cursor < m) :
      ∃ z, ExecWithin width step y z (budget m - 2) ∧
        P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    let j : Fin m := ⟨y.regs cursor, hj⟩
    obtain ⟨z, hz, hzRegs, hzCur, hzLim, hf', hmem⟩ :=
      sweep_step hu D scramble rank alphabet haLen haN hget l hvalid hwidth j y hy.1 rfl hy.2.2.1
    exact ⟨z, hz, ⟨hzRegs, hzLim.trans hy.2.1, hf', fun a ha => (hmem a ha).trans (hy.2.2.2 a ha)⟩, hzCur⟩
  have hx : P (x.regs cursor) x := by
    refine ⟨hr, hl, ?_, fun _ _ => rfl⟩
    simpa only [hc, assignmentPrefix_zero] using hm
  obtain ⟨y, hy, hp, _⟩ := ExecWithin.loop_count P (fun _ h => h.2.1) hbody (by omega) hx
  have h₂ : 2 ≤ budget m := by unfold budget; omega
  refine ⟨y, by simpa [code, hc, Nat.sub_add_cancel h₂, Nat.mul_comm] using hy, hp.2.2.1, ?_, hp.2.2.2⟩
  intro j
  rw [hp.2.2.1.ranks j, assignmentPrefix_some, choiceCode, Option.elim_some]

end Rubik.Cube.Slotnet61.IntegerScores.DepthPass
