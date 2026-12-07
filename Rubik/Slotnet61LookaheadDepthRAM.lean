module

public import Rubik.Slotnet61LookaheadTrials
import all Rubik.Slotnet61TrialRAM
import Mathlib.Tactic

/-! Select one depth and update the live products using the native
score-and-commit code. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Scores

open Finset Cslib.WordRAM IntegerScores DepthSelection

attribute [local irreducible] letters

def StaticRecord {m : ℕ} (mem : ℕ → ℕ) (addr sel : ℕ)
    (e : Entry m) (policy : RoutingPolicy) (u : ℕ) (scramble : List (Move m)) (j : Fin m)
    (p : Fin m → Option EvenWires) (a c : EvenWires) (rank : EvenWires ≃ Fin letters) : Prop :=
  let t := trial e policy u scramble j p a c
  mem (mem addr) = product (entryColumn e) policy scramble p c ∧
    mem (addr + 1) = t.divisor ∧ mem (addr + 2) = t.factor ∧
    mem (addr + 3) = weight u e.rows.card (blockLimit e.stage u) ∧
    mem (mem sel) = choiceCode rank (e.columnForTrial j p a) ∧
    mem (sel + 1) = (rank c).val

private theorem argmin_rank {A : Type*} [DecidableEq A] {n : ℕ}
    (f : Fin n ↪ A) (measure : A → ℕ) (i : Fin n)
    (hm : ∀ j, measure (f i) ≤ measure (f j) ∧ (measure (f i) = measure (f j) → i.val ≤ j.val)) :
    (List.ofFn f).argmin measure = some (f i) := by
  let xs := List.ofFn f
  have hlen : xs.length = n := List.length_ofFn
  have hi : i.val < xs.length := by simpa only [hlen] using i.isLt
  have hn : xs.Nodup := List.nodup_ofFn.mpr f.injective
  have hget (j : ℕ) (hj : j < xs.length) : xs[j] = f ⟨j, by simpa only [hlen] using hj⟩ :=
    List.getElem_ofFn hj
  have harg : xs.argmin measure = some xs[i.val] := by
    apply IntegerScores.ColumnScoresRAM.argmin_of_first xs measure hn i.val hi
    intro j hj
    rw [hget i.val hi, hget j hj]
    exact hm ⟨j, by simpa only [hlen] using hj⟩
  exact harg.trans (congrArg some (hget i.val hi))


theorem execDepth {m u W w src sel store : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (hw : wordWidth m u ≤ w) (policy : RoutingPolicy) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (hp : p j = none)
    (rank : EvenWires ≃ Fin letters) (x : Data 35) :
    let xs := trialList (blocks u W D) j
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
    mr.regs ColumnScoreMinRAM.cost = ceiling m u →
    x.regs choiceAddr = store →
    sel + 2 * (n * q) ≤ src →
    Fits w (termBase src n q + 4) → Fits w q →
    (∀ (i : Fin q) (k : Fin n),
      let (e, c) := xs.get k
      StaticRecord x.mem (termBase src n i.val + 4 * k.val) (selectorBase sel n i.val + 2 * k.val)
        e policy u scramble j p (rank.symm i) c rank) →
    (∀ i < n * q, x.mem (sel + 2 * i) < src) →
    (∀ i < n * q, x.mem (src + 4 * i) < src ∧ x.mem (src + 4 * i) ≠ store) →
    (∀ i < q, ∀ a < n, ∀ b < n,
      x.mem (termBase src n i + 4 * a) = x.mem (termBase src n i + 4 * b) → a = b) →
    ∃ y, ExecWithin w code x y (20 * (n * q) + ((17 * n + 11) * q + 14 * n) + 11) ∧
      ∃ i : Fin q,
        y.mem store = i.val ∧
        rank.symm i = ColumnConditionalExpectation.bestChoice (alphabetList rank) 1
          ((events u W D).map fun e => e.event policy u scramble) p j ∧
        (∀ k : Fin n,
          let (e, c) := xs.get k
          y.mem (x.mem (termBase src n i.val + 4 * k.val)) =
            product (entryColumn e) policy scramble (Function.update p j (some (rank.symm i))) c) ∧
        ∀ addr, addr ≠ store → (∀ k < n, addr ≠ x.mem (termBase src n i.val + 4 * k)) →
          (∀ t < n * q, addr ≠ src + 4 * t + 3) → y.mem addr = x.mem addr := by
  intro xs n q wr sr mr hwreg hc hsreg hi hsrc hcost hstore hsel hspace
    hqFit hstatic hchoices hcache hdistinct
  have hq : 0 < q := by change 0 < letters; rw [letters_eq]; exact Fintype.card_pos
  let e (k : Fin n) := (xs.get k).1
  let c (k : Fin n) := (xs.get k).2
  let cache (k : Fin n) := product (entryColumn (e k)) policy scramble p (c k)
  let ts (i : Fin q) (k : Fin n) := trial (e k) policy u scramble j p (rank.symm i) (c k)
  have ht (k : Fin n) : e k ∈ adjacent (blocks u W D) j := by
    obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp (List.get_mem xs k)
    obtain ⟨a, _, he⟩ := List.mem_map.mp hv'
    exact (show v = e k from congrArg Prod.fst he) ▸ hv
  have hv (k : Fin n) := adjacent_valid D j (ht k)
  have hrep (i : Fin q) (k : Fin n) :
      cache k / (ts i k).divisor * (ts i k).factor =
        product (entryColumn (e k)) policy scramble (Function.update p j (some (rank.symm i))) (c k) :=
    trial_replacement _ policy u scramble j p _ _ (List.mem_filter.mp (ht k)).2 (hv k).1 hp
  let measure a := incidentScore policy u scramble (events u W D) j (Function.update p j (some a))
  have hscore (i : Fin q) : (∑ k, (ts i k).value (cache k)) = measure (rank.symm i) := by
    simpa only [measure, ts, cache, e, c, ← Fin.sum_univ_fun_getElem, ← List.get_eq_getElem] using
      sum_trialList D policy scramble j p (rank.symm i) hp
  have hrecords (i : Fin q) (k : Fin n) :
      let addr := termBase src n i.val + 4 * k.val
      x.mem (x.mem addr) = cache k ∧ x.mem (addr + 1) = (ts i k).divisor ∧
        x.mem (addr + 2) = (ts i k).factor ∧
        ColumnTrialWeightsRAM.termWeight x.mem src sel q (n * i.val + k.val) = (ts i k).weight := by
    obtain ⟨h₀, h₁, h₂, hscale, hchoice, hcol⟩ := hstatic i k
    refine ⟨h₀, h₁, h₂, ?_⟩
    have ha : src + 4 * (n * i.val + k.val) = termBase src n i.val + 4 * k.val := by
      unfold termBase; ring
    have hs : sel + 2 * (n * i.val + k.val) = selectorBase sel n i.val + 2 * k.val := by
      unfold selectorBase; ring
    simp only [ColumnTrialWeightsRAM.termWeight, ha, hs, hscale, hchoice, hcol]
    exact (trial_weight _ policy u scramble j p _ _ rank).symm
  obtain ⟨y, hy, i, hyStore, hmin, hupdated, hf⟩ :=
    DepthSelection.execRecords x cache ts hq hwreg hc hsreg hi hsrc hcost hstore hsel
      hspace hqFit hrecords hchoices hcache
      (fun i k => trial_weight_fits hw _ policy scramble j p _ _ (hv k).2.1) hdistinct
      (fun i k => trial_divisor_pos _ policy u scramble j p _ _)
      (fun k => product_fits hw _ policy scramble p _ (hv k).2.1)
      (fun i k => (hrep i k).symm ▸ product_fits hw _ policy scramble _ _ (hv k).2.1)
      (fun i => (hscore i).symm ▸ score_lt_ceiling hu D policy scramble j _) (ceiling_fits hw)
  refine ⟨y, hy, i, hyStore, ?_, fun k => (hupdated k).trans (hrep i k), hf⟩
  have harg : (alphabetList rank).argmin measure = some (rank.symm i) :=
    argmin_rank rank.symm.toEmbedding measure i (fun j => by
      have hj := hmin j
      rwa [hscore i, hscore j] at hj)
  rw [← choose_eq policy u scramble (events u W D) (fun e he => (events_valid D he).2.1)]
  change rank.symm i = ((alphabetList rank).argmin measure).getD 1
  rw [harg, Option.getD_some]


end Rubik.Cube.Slotnet61.Lookahead.Scores
