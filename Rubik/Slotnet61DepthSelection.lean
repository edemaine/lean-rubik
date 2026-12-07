module

public import Rubik.Slotnet61TrialPreparation
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Prepare the weights of all candidates in a single pass, then select a rank,
update the event cache, and store the chosen rank. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthSelection

open Cslib.WordRAM

attribute [local irreducible] letters trialList gridSelection

def weightsBank (a : Fin 17) : Fin 35 := Fin.castLE (by decide) a
def selectBank (a : Fin 17) : Fin 35 := Fin.castLE (by decide) (Fin.natAdd 17 a)

abbrev choiceAddr : Fin 35 := 34
abbrev choiceRank : Fin 35 := selectBank ColumnSelectionRAM.best

def save : Code .standard 35 := ram[*choiceAddr ← choiceRank]

def code : Code .standard 35 :=
  .seq (ColumnTrialWeightsRAM.code.rename weightsBank)
    (.seq (ColumnSelectionRAM.code.rename selectBank) save)

private theorem weights_injective : Function.Injective weightsBank := Fin.castLE_injective (by decide)
private theorem select_injective : Function.Injective selectBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem not_weights {r : Fin 35} (hr : 17 ≤ r.val) (i : Fin 17) : weightsBank i ≠ r :=
  fun h => by have hv := congrArg Fin.val h; change i.val = r.val at hv; omega

private theorem not_select {r : Fin 35} (hr : r = choiceAddr) (i : Fin 17) : selectBank i ≠ r :=
  fun h => by have hv := congrArg Fin.val h; rw [hr] at hv; change 17 + i.val = 34 at hv; omega

def alphabetList (rank : EvenWires ≃ Fin letters) : List EvenWires := List.ofFn rank.symm

@[simp] theorem alphabetList_length (rank : EvenWires ≃ Fin letters) :
    (alphabetList rank).length = letters := List.length_ofFn

theorem alphabetList_nodup (rank : EvenWires ≃ Fin letters) : (alphabetList rank).Nodup := by
  rw [alphabetList, List.ofFn_eq_map]
  exact (List.nodup_finRange _).map rank.symm.injective

theorem mem_alphabetList (rank : EvenWires ≃ Fin letters) (a : EvenWires) :
    a ∈ alphabetList rank := List.mem_ofFn.mpr ⟨rank a, rank.symm_apply_apply a⟩

theorem alphabetList_get (rank : EvenWires ≃ Fin letters) (i : Fin (alphabetList rank).length) :
    (alphabetList rank).get i = rank.symm (i.cast (alphabetList_length rank)) := by
  have hi : i.val < (List.ofFn rank.symm).length := i.isLt
  change (List.ofFn rank.symm)[i.val]'hi = _
  rw [List.getElem_ofFn]
  rfl

def termBase (src n i : ℕ) : ℕ := src + 4 * n * i
def selectorBase (sel n i : ℕ) : ℕ := sel + 2 * n * i

private theorem flatten_lt {n q i k : ℕ} (hi : i < q) (hk : k < n) : n * i + k < n * q := by
  calc
    _ < n * (i + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hi

private theorem flatten_eq {n q t : ℕ} (ht : t < n * q) :
    ∃ i : Fin q, ∃ k : Fin n, t = n * i.val + k.val := by
  have hn : 0 < n := by by_contra! he; rw [show n = 0 by omega] at ht; simp at ht
  exact ⟨⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr (by simpa only [Nat.mul_comm] using ht)⟩,
    ⟨t % n, Nat.mod_lt _ hn⟩, (Nat.div_add_mod ..).symm⟩

private theorem term_offset (src n i k : ℕ) : src + 4 * (n * i + k) = termBase src n i + 4 * k := by
  unfold termBase
  ring

private theorem selector_offset (sel n i k : ℕ) :
    sel + 2 * (n * i + k) = selectorBase sel n i + 2 * k := by
  unfold selectorBase
  ring

/-- Run the full depth step from fixed factor records and the live cache.
The selector reads the current rank stored at each term's choice address. -/
theorem exec {m u W wordWidth src sel store : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (hwidth : scoreWordWidth m u < wordWidth) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (hp : p j = none)
    (rank : EvenWires ≃ Fin letters) (alphabet : List EvenWires)
    (haLen : alphabet.length = letters) (haNodup : alphabet.Nodup)
    (hget : ∀ i : Fin alphabet.length, alphabet.get i = rank.symm (i.cast haLen))
    (x : Data 35) :
    let blocks := gridSelection u W D
    let xs := trialList blocks j
    let n := xs.length
    let q := letters
    let wr := x.comap weightsBank
    let sr := x.comap selectBank
    let mr := sr.comap ColumnSelectionRAM.selectBank
    ColumnTrialWeightsRAM.Registers wr src sel (n * q) q →
    wr.regs ColumnTrialWeightsRAM.cursor = 0 →
    ColumnScoreMinRAM.Registers mr n q →
    mr.regs ColumnScoreMinRAM.index = 0 →
    sr.regs ColumnSelectionRAM.source = src →
    mr.regs ColumnScoreMinRAM.cost = 2 ^ scoreWordWidth m u →
    x.regs choiceAddr = store →
    sel + 2 * (n * q) ≤ src →
    Fits wordWidth (termBase src n q + 4) → Fits wordWidth q →
    (∀ i : Fin q, StaticTrial x.mem (termBase src n i.val) (selectorBase sel n i.val)
      u scramble j p (rank.symm i) rank xs) →
    (∀ i < n * q, x.mem (sel + 2 * i) < src) →
    (∀ i < n * q, x.mem (src + 4 * i) < src ∧ x.mem (src + 4 * i) ≠ store) →
    (∀ i : Fin q, ∀ k : Fin n,
      let ec := xs.get k
      Fits wordWidth (ec.1.trial u scramble j p (rank.symm i) ec.2).weight) →
    (∀ i < q, ∀ a < n, ∀ b < n,
      x.mem (termBase src n i + 4 * a) = x.mem (termBase src n i + 4 * b) → a = b) →
    ∃ y, ExecWithin wordWidth code x y (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11) ∧
      ∃ i : Fin q,
        y.mem store = i.val ∧ rank.symm i = choose u scramble blocks j p alphabet ∧
        (∀ k : Fin n,
          let ec := xs.get k
          y.mem (x.mem (termBase src n i.val + 4 * k.val)) =
            product ec.1.stage scramble ec.1.rows ec.1.column (Function.update p j (some (rank.symm i))) ec.2) ∧
        ∀ addr, addr ≠ store → (∀ k < n, addr ≠ x.mem (termBase src n i.val + 4 * k)) →
          (∀ t < n * q, addr ≠ src + 4 * t + 3) → y.mem addr = x.mem addr := by
  intro blocks xs n q wr sr mr hwreg hc hsreg hi hsrc hcost hstore hsel hspace
    hqFit hstatic hchoices hcache hfits hdistinct
  have hq : 0 < q := by change 0 < letters; rw [letters_eq]; exact Fintype.card_pos
  have hAt (i : Fin q) (k : Fin n) :
      let ec := xs.get k
      ColumnTrialWeightsRAM.termWeight x.mem src sel q (n * i.val + k.val) =
        (ec.1.trial u scramble j p (rank.symm i) ec.2).weight := by
    obtain ⟨_, _, _, hb, hc, hr⟩ := hstatic i k
    simp only [ColumnTrialWeightsRAM.termWeight, term_offset, selector_offset]
    rw [hb, hc, hr]
    exact (Entry.trial_weight _ _ _ _ _ _ _ rank).symm
  have hfit' (t : ℕ) (ht : t < n * q) :
      Fits wordWidth (ColumnTrialWeightsRAM.termWeight wr.mem src sel q t) := by
    obtain ⟨a, k, rfl⟩ := flatten_eq ht
    change Fits wordWidth (ColumnTrialWeightsRAM.termWeight x.mem src sel q (n * a.val + k.val))
    rw [hAt a k]
    exact hfits a k
  have hspace' : Fits wordWidth (src + 4 * (n * q) + 4) := by
    simpa only [termBase, Nat.mul_assoc] using hspace
  have hselFit (t : ℕ) (ht : t < n * q) : Fits wordWidth (wr.mem (sel + 2 * t)) :=
    hspace'.of_le (by
      have hh := hchoices t ht
      change x.mem (sel + 2 * t) ≤ _
      omega)
  obtain ⟨a, he, ⟨haw, haf⟩, haRegs⟩ := ExecWithin.rename_post weights_injective
    (ColumnTrialWeightsRAM.exec wr hwreg hc hsel hspace'
      (fun t ht => Or.inl (hchoices t ht)) hselFit hfit')
  have frame (i : ℕ) (h : ∀ t < n * q, i ≠ src + 4 * t + 3) : a.mem i = x.mem i := haf i h
  have hpres (r : Fin 17) : (a.comap selectBank).regs r = sr.regs r := by
    change a.regs (selectBank r) = x.regs (selectBank r)
    exact haRegs _ (not_weights (show 17 ≤ 17 + r.val by omega))
  have hword (i : ℕ) (k : ℕ) : a.mem (termBase src n i + 4 * k) = x.mem (termBase src n i + 4 * k) := by
    apply frame
    rw [← term_offset]
    intro t ht
    omega
  have hprepared (i : Fin q) : PreparedTrial a.mem (termBase src n i.val) u scramble j p (rank.symm i) xs := by
    intro k
    obtain ⟨hval, hdiv, hfac, _, _, _⟩ := hstatic i k
    have hk : n * i.val + k.val < n * q := flatten_lt i.isLt k.isLt
    have hptr : x.mem (termBase src n i.val + 4 * k.val) < src := by
      rw [← term_offset]
      exact (hcache _ hk).1
    have hcacheFrame : a.mem (x.mem (termBase src n i.val + 4 * k.val)) =
        x.mem (x.mem (termBase src n i.val + 4 * k.val)) :=
      frame _ (fun t ht => by omega)
    have h₁ : a.mem (termBase src n i.val + 4 * k.val + 1) =
        x.mem (termBase src n i.val + 4 * k.val + 1) :=
      frame _ (by rw [← term_offset]; intro t ht; omega)
    have h₂ : a.mem (termBase src n i.val + 4 * k.val + 2) =
        x.mem (termBase src n i.val + 4 * k.val + 2) :=
      frame _ (by rw [← term_offset]; intro t ht; omega)
    have hw := (haw _ hk).trans (hAt i k)
    change a.mem (src + 4 * (n * i.val + k.val) + 3) = _ at hw
    rw [term_offset] at hw
    have h₀ : a.mem (a.mem (termBase src n i.val + 4 * k.val)) =
        x.mem (x.mem (termBase src n i.val + 4 * k.val)) :=
      (congrArg a.mem (hword i.val k.val)).trans hcacheFrame
    exact ⟨h₀.trans hval, h₁.trans hdiv, h₂.trans hfac, hw⟩
  have hbase (i : ℕ) (hi : i < q) (k : ℕ) (hk : k < n) :
      x.mem (termBase src n i + 4 * k) < src ∧ x.mem (termBase src n i + 4 * k) ≠ store := by
    rw [← term_offset]
    exact hcache _ (flatten_lt hi hk)
  have hmin (r : Fin 16) :
      ((a.comap selectBank).comap ColumnSelectionRAM.selectBank).regs r = mr.regs r :=
    hpres (ColumnSelectionRAM.selectBank r)
  have hregs : ColumnScoreMinRAM.Registers ((a.comap selectBank).comap ColumnSelectionRAM.selectBank)
      n alphabet.length := by
    rw [haLen]
    exact ⟨(hmin _).trans hsreg.trials, (hmin _).trans hsreg.terms,
      (hmin _).trans hsreg.increment, (hmin _).trans hsreg.recordWidth, (hmin _).trans hsreg.trialWidth⟩
  have hltQ {i : ℕ} (hi : i < alphabet.length) : i < q := by
    have hh : alphabet.length = q := haLen
    rwa [← hh]
  have hltAlpha {i : ℕ} (hi : i < q) : i < alphabet.length := by rwa [haLen]
  have hapos : 0 < alphabet.length := hltAlpha hq
  have hprep (i : Fin alphabet.length) :
      PreparedTrial (a.comap selectBank).mem (termBase src n i.val) u scramble j p (alphabet.get i) xs := by
    rw [hget]
    exact hprepared (i.cast haLen)
  obtain ⟨b, hb, ⟨hi', hchoice, hupdated, hbFrame⟩, hbRegs⟩ := ExecWithin.rename_post select_injective
    (ColumnScoresRAM.exec_grid_choice hu D hwidth scramble j p hp alphabet
      haNodup hapos (a.comap selectBank) hregs
      ((hmin _).trans hi) ((hpres _).trans hsrc) ((hmin _).trans hcost)
      (by simpa only [haLen, termBase] using hspace)
      (by rwa [haLen]) hprep
      (fun i hi k hk => by
        change Fits wordWidth (a.mem (termBase src n i + 4 * k))
        rw [hword i k]
        exact hspace'.of_le (by have hh := (hbase i (hltQ hi) k hk).1; omega))
      (fun i hi a₁ ha₁ a₂ ha₂ heq => by
        change a.mem (termBase src n i + 4 * a₁) = a.mem (termBase src n i + 4 * a₂) at heq
        rw [hword i a₁, hword i a₂] at heq
        exact hdistinct i (hltQ hi) a₁ ha₁ a₂ ha₂ heq)
      (fun i hi k hk => by
        apply Or.inl
        change a.mem (termBase src n i + 4 * k) < termBase src n i
        rw [hword i k]
        exact ((hbase i (hltQ hi) k hk).1).trans_le (Nat.le_add_right ..)))
  let i : Fin q := ⟨b.regs choiceRank, hltQ hi'⟩
  have hiAlpha : i.val < alphabet.length := hltAlpha i.isLt
  have hl : alphabet[b.regs choiceRank]?.getD 1 = rank.symm i := by
    rw [List.getElem?_eq_getElem hiAlpha, Option.getD_some]
    exact hget ⟨i.val, hiAlpha⟩
  have hbStore : b.regs choiceAddr = store :=
    (hbRegs _ (not_select rfl)).trans ((haRegs _ (not_weights (by decide))).trans hstore)
  let y := b.write store i.val
  have hsave : ExecWithin wordWidth save b y 1 := by
    simpa only [save, y, i, hbStore] using (ExecWithin.store (B := .standard) (w := wordWidth)
      (x := b) (a := choiceAddr) (s := choiceRank))
  have htime : ExecWithin wordWidth code x y
      (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11) := by
    unfold code
    have hb' : ExecWithin wordWidth (ColumnSelectionRAM.code.rename selectBank) a b
        ((17 * n + 11) * q + 14 * n + 8) := by
      simpa only [haLen] using hb
    exact (he.seq (hb'.seq hsave)).mono (by omega)
  refine ⟨y, htime, i, Function.update_self .., hl.symm.trans hchoice, ?_, ?_⟩
  · intro k
    have h := hupdated k
    change b.mem (a.mem (termBase src n i.val + 4 * k.val)) =
      product _ _ _ _ (Function.update p j (some (alphabet[i.val]?.getD 1))) _ at h
    rw [hword i.val k.val, hl] at h
    change Function.update b.mem store i.val (x.mem (termBase src n i.val + 4 * k.val)) = _
    rw [Function.update_of_ne (hbase i.val i.isLt k.val k.isLt).2]
    exact h
  · intro addr hne hcache' hweights
    change Function.update b.mem store i.val addr = _
    rw [Function.update_of_ne hne]
    have hkeep := hbFrame addr (by
      intro k hk
      change addr ≠ a.mem (termBase src n i.val + 4 * k)
      rw [hword i.val k]
      exact hcache' k hk)
    exact hkeep.trans (frame addr hweights)

/-- Execute one depth from encoded factor records, using a caller-supplied
interpretation of the candidate scores and cache entries. -/
theorem execRecords {n q wordWidth src sel store ceiling : ℕ} (x : Data 35)
    (cache : Fin n → ℕ) (terms : Fin q → Fin n → TrialTerm) (hq : 0 < q) :
    let wr := x.comap weightsBank
    let sr := x.comap selectBank
    let mr := sr.comap ColumnSelectionRAM.selectBank
    ColumnTrialWeightsRAM.Registers wr src sel (n * q) q →
    wr.regs ColumnTrialWeightsRAM.cursor = 0 →
    ColumnScoreMinRAM.Registers mr n q →
    mr.regs ColumnScoreMinRAM.index = 0 →
    sr.regs ColumnSelectionRAM.source = src →
    mr.regs ColumnScoreMinRAM.cost = ceiling →
    x.regs choiceAddr = store →
    sel + 2 * (n * q) ≤ src →
    Fits wordWidth (termBase src n q + 4) → Fits wordWidth q →
    (∀ (i : Fin q) (k : Fin n),
      let addr := termBase src n i.val + 4 * k.val
      x.mem (x.mem addr) = cache k ∧ x.mem (addr + 1) = (terms i k).divisor ∧
        x.mem (addr + 2) = (terms i k).factor ∧
        ColumnTrialWeightsRAM.termWeight x.mem src sel q (n * i.val + k.val) = (terms i k).weight) →
    (∀ i < n * q, x.mem (sel + 2 * i) < src) →
    (∀ i < n * q, x.mem (src + 4 * i) < src ∧ x.mem (src + 4 * i) ≠ store) →
    (∀ (i : Fin q) (k : Fin n), Fits wordWidth (terms i k).weight) →
    (∀ i < q, ∀ a < n, ∀ b < n,
      x.mem (termBase src n i + 4 * a) = x.mem (termBase src n i + 4 * b) → a = b) →
    (∀ i k, 0 < (terms i k).divisor) →
    (∀ k, Fits wordWidth (cache k)) →
    (∀ i k, Fits wordWidth (cache k / (terms i k).divisor * (terms i k).factor)) →
    (∀ i, (∑ k, (terms i k).value (cache k)) < ceiling) →
    Fits wordWidth ceiling →
    ∃ y, ExecWithin wordWidth code x y (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11) ∧
      ∃ i : Fin q,
        y.mem store = i.val ∧
        (∀ j : Fin q, (∑ k, (terms i k).value (cache k)) ≤ (∑ k, (terms j k).value (cache k)) ∧
          ((∑ k, (terms i k).value (cache k)) = (∑ k, (terms j k).value (cache k)) → i.val ≤ j.val)) ∧
        (∀ k : Fin n, y.mem (x.mem (termBase src n i.val + 4 * k.val)) =
          cache k / (terms i k).divisor * (terms i k).factor) ∧
        ∀ addr, addr ≠ store → (∀ k < n, addr ≠ x.mem (termBase src n i.val + 4 * k)) →
          (∀ t < n * q, addr ≠ src + 4 * t + 3) → y.mem addr = x.mem addr := by
  intro wr sr mr hwreg hc hsreg hi hsrc hcost hstore hsel hspace
    hqFit hstatic hchoices hcache hfits hdistinct hdiv hcacheVal hnew hceiling hceilingFit
  have hAt (i : Fin q) (k : Fin n) :
      ColumnTrialWeightsRAM.termWeight x.mem src sel q (n * i.val + k.val) =
        (terms i k).weight := by
    obtain ⟨_, _, _, hw⟩ := hstatic i k
    simpa only [ColumnTrialWeightsRAM.termWeight, term_offset, selector_offset] using hw
  have hfit' (t : ℕ) (ht : t < n * q) :
      Fits wordWidth (ColumnTrialWeightsRAM.termWeight wr.mem src sel q t) := by
    obtain ⟨a, k, rfl⟩ := flatten_eq ht
    change Fits wordWidth (ColumnTrialWeightsRAM.termWeight x.mem src sel q (n * a.val + k.val))
    rw [hAt a k]
    exact hfits a k
  have hspace' : Fits wordWidth (src + 4 * (n * q) + 4) := by
    simpa only [termBase, Nat.mul_assoc] using hspace
  have hselFit (t : ℕ) (ht : t < n * q) : Fits wordWidth (wr.mem (sel + 2 * t)) :=
    hspace'.of_le (by
      have hh := hchoices t ht
      change x.mem (sel + 2 * t) ≤ _
      omega)
  obtain ⟨a, he, ⟨haw, haf⟩, haRegs⟩ := ExecWithin.rename_post weights_injective
    (ColumnTrialWeightsRAM.exec wr hwreg hc hsel hspace'
      (fun t ht => Or.inl (hchoices t ht)) hselFit hfit')
  have frame (i : ℕ) (h : ∀ t < n * q, i ≠ src + 4 * t + 3) : a.mem i = x.mem i := haf i h
  have hpres (r : Fin 17) : (a.comap selectBank).regs r = sr.regs r := by
    change a.regs (selectBank r) = x.regs (selectBank r)
    exact haRegs _ (not_weights (show 17 ≤ 17 + r.val by omega))
  have hword (i : ℕ) (k : ℕ) : a.mem (termBase src n i + 4 * k) = x.mem (termBase src n i + 4 * k) := by
    apply frame
    rw [← term_offset]
    intro t ht
    omega
  have hprepared (i : Fin q) (k : Fin n) :
      let addr := termBase src n i.val + 4 * k.val
      a.mem (a.mem addr) = cache k ∧ a.mem (addr + 1) = (terms i k).divisor ∧
        a.mem (addr + 2) = (terms i k).factor ∧ a.mem (addr + 3) = (terms i k).weight := by
    obtain ⟨hval, hdiv, hfac, _⟩ := hstatic i k
    have hk : n * i.val + k.val < n * q := flatten_lt i.isLt k.isLt
    have hptr : x.mem (termBase src n i.val + 4 * k.val) < src := by
      rw [← term_offset]
      exact (hcache _ hk).1
    have hcacheFrame : a.mem (x.mem (termBase src n i.val + 4 * k.val)) =
        x.mem (x.mem (termBase src n i.val + 4 * k.val)) :=
      frame _ (fun t ht => by omega)
    have h₁ : a.mem (termBase src n i.val + 4 * k.val + 1) =
        x.mem (termBase src n i.val + 4 * k.val + 1) :=
      frame _ (by rw [← term_offset]; intro t ht; omega)
    have h₂ : a.mem (termBase src n i.val + 4 * k.val + 2) =
        x.mem (termBase src n i.val + 4 * k.val + 2) :=
      frame _ (by rw [← term_offset]; intro t ht; omega)
    have hw := (haw _ hk).trans (hAt i k)
    change a.mem (src + 4 * (n * i.val + k.val) + 3) = _ at hw
    rw [term_offset] at hw
    have h₀ : a.mem (a.mem (termBase src n i.val + 4 * k.val)) =
        x.mem (x.mem (termBase src n i.val + 4 * k.val)) :=
      (congrArg a.mem (hword i.val k.val)).trans hcacheFrame
    exact ⟨h₀.trans hval, h₁.trans hdiv, h₂.trans hfac, hw⟩
  have hbase (i : ℕ) (hi : i < q) (k : ℕ) (hk : k < n) :
      x.mem (termBase src n i + 4 * k) < src ∧ x.mem (termBase src n i + 4 * k) ≠ store := by
    rw [← term_offset]
    exact hcache _ (flatten_lt hi hk)
  have hmin (r : Fin 16) :
      ((a.comap selectBank).comap ColumnSelectionRAM.selectBank).regs r = mr.regs r :=
    hpres (ColumnSelectionRAM.selectBank r)
  have hregs : ColumnScoreMinRAM.Registers ((a.comap selectBank).comap ColumnSelectionRAM.selectBank)
      n q :=
    ⟨(hmin _).trans hsreg.trials, (hmin _).trans hsreg.terms,
      (hmin _).trans hsreg.increment, (hmin _).trans hsreg.recordWidth, (hmin _).trans hsreg.trialWidth⟩
  let score (i : Fin q) := ∑ k : Fin n, (terms i k).value (cache k)
  have hreplacement (i : Fin q) (k : Fin n) :
      ColumnScoresRAM.replacement a.mem (termBase src n i.val + 4 * k.val) =
        cache k / (terms i k).divisor * (terms i k).factor := by
    obtain ⟨h₀, h₁, h₂, _⟩ := hprepared i k
    simp only [ColumnScoresRAM.replacement, ColumnScoresRAM.quotient, h₀, h₁, h₂]
  have hscore (i : Fin q) : ColumnScoreMinRAM.first a.mem src n i.val = score i := by
    rw [ColumnScoreMinRAM.first, ColumnScoresRAM.prefixScore, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [ColumnScoresRAM.contribution]
    change ColumnScoresRAM.replacement a.mem (termBase src n i.val + 4 * k.val) *
      a.mem (termBase src n i.val + 4 * k.val + 3) = _
    rw [hreplacement i k, (hprepared i k).2.2.2]
    rfl
  have htrial (i : ℕ) (hi : i < q) :
      ColumnScoreMinRAM.FitsTrial wordWidth a.mem (termBase src n i) n := by
    let I : Fin q := ⟨i, hi⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [(hprepared I ⟨j, hj⟩).2.1]
      exact hdiv I ⟨j, hj⟩
    · intro j hj
      rw [hword]
      exact hspace'.of_le (by have := (hbase i hi j hj).1; omega)
    · intro j hj
      rw [(hprepared I ⟨j, hj⟩).1]
      exact hcacheVal ⟨j, hj⟩
    · intro j hj
      rw [hreplacement I ⟨j, hj⟩]
      exact hnew I ⟨j, hj⟩
    · change Fits wordWidth (ColumnScoreMinRAM.first a.mem src n I.val)
      rw [hscore I]
      exact (hceiling I).trans hceilingFit
  obtain ⟨b, hb, ⟨hi', hchoice, hupdated, hbFrame⟩, hbRegs⟩ := ExecWithin.rename_post select_injective
    (ColumnSelectionRAM.exec (a.comap selectBank) hregs hq ((hmin _).trans hi)
      ((hpres _).trans hsrc) ((hmin _).trans hcost) hspace hqFit htrial
      (fun i hi => (hscore ⟨i, hi⟩).trans_lt (hceiling ⟨i, hi⟩))
      (fun i hi a₁ ha₁ a₂ ha₂ heq => by
        change a.mem (termBase src n i + 4 * a₁) = a.mem (termBase src n i + 4 * a₂) at heq
        rw [hword i a₁, hword i a₂] at heq
        exact hdistinct i hi a₁ ha₁ a₂ ha₂ heq)
      (fun i hi k hk => by
        apply Or.inl
        change a.mem (termBase src n i + 4 * k) < termBase src n i
        rw [hword i k]
        exact ((hbase i hi k hk).1).trans_le (Nat.le_add_right ..)))
  let i : Fin q := ⟨b.regs choiceRank, hi'⟩
  have hbStore : b.regs choiceAddr = store :=
    (hbRegs _ (not_select rfl)).trans ((haRegs _ (not_weights (by decide))).trans hstore)
  let y := b.write store i.val
  have hsave : ExecWithin wordWidth save b y 1 := by
    simpa only [save, y, i, hbStore] using (ExecWithin.store (B := .standard) (w := wordWidth)
      (x := b) (a := choiceAddr) (s := choiceRank))
  have htime : ExecWithin wordWidth code x y
      (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11) := by
    unfold code
    have hb' : ExecWithin wordWidth (ColumnSelectionRAM.code.rename selectBank) a b
        ((17 * n + 11) * q + 14 * n + 8) := by
      exact hb
    exact (he.seq (hb'.seq hsave)).mono (by omega)
  refine ⟨y, htime, i, Function.update_self .., ?_, ?_, ?_⟩
  · intro j
    have h := hchoice j.val j.isLt
    change ColumnScoreMinRAM.first a.mem src n i.val ≤ ColumnScoreMinRAM.first a.mem src n j.val ∧
      (ColumnScoreMinRAM.first a.mem src n i.val = ColumnScoreMinRAM.first a.mem src n j.val → i.val ≤ j.val) at h
    rwa [hscore i, hscore j] at h
  · intro k
    have h := hupdated k.val k.isLt
    change b.mem (a.mem (termBase src n i.val + 4 * k.val)) =
      ColumnScoresRAM.replacement a.mem (termBase src n i.val + 4 * k.val) at h
    rw [hword i.val k.val, hreplacement i k] at h
    change Function.update b.mem store i.val (x.mem (termBase src n i.val + 4 * k.val)) = _
    rw [Function.update_of_ne (hbase i.val i.isLt k.val k.isLt).2]
    exact h
  · intro addr hne hcache' hweights
    change Function.update b.mem store i.val addr = _
    rw [Function.update_of_ne hne]
    have hkeep := hbFrame addr (by
      intro k hk
      change addr ≠ a.mem (termBase src n i.val + 4 * k)
      rw [hword i.val k]
      exact hcache' k hk)
    exact hkeep.trans (frame addr hweights)

end Rubik.Cube.Slotnet61.IntegerScores.DepthSelection
