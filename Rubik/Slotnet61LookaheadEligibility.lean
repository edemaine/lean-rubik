module

public import Rubik.Slotnet61LookaheadFirstGoodPolicy
import Mathlib.Tactic

/-! Eligibility is determined by the number of successful continuations
to the exceptional first-finisher palettes. Counts for both stage-two
labels can be propagated through the splitter before applying the
fallback rule. -/

public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork Finset

/-- Count all binary continuation words whose output passes a terminal test. -/
def continuationCount {S : Type*} (accept : S → Bool) :
    List (Bool → Equiv.Perm S) → S → Nat
  | [], x => (accept x).toNat
  | stage :: rest, x =>
    continuationCount accept rest (stage false x) + continuationCount accept rest (stage true x)

theorem continuationCount_le {S : Type*} (p q : S → Bool)
    (h : ∀ x, p x = true → q x = true) (stages : List (Bool → Equiv.Perm S)) (x : S) :
    continuationCount p stages x ≤ continuationCount q stages x := by
  induction stages generalizing x with
  | nil =>
    simp only [continuationCount]
    cases hp : p x with
    | false => simp
    | true => simp [h x hp]
  | cons stage rest ih =>
    exact Nat.add_le_add (ih (stage false x)) (ih (stage true x))

/-- A symmetry of the terminal test that commutes with every stage
preserves all backward counts, so each orbit needs only one representative. -/
theorem continuationCount_symmetry {S : Type*} (accept : S → Bool) (symmetry : S → S)
    (terminal : ∀ x, accept (symmetry x) = accept x)
    (stages : List (Bool → Equiv.Perm S))
    (commutes : ∀ stage ∈ stages, ∀ bit x, stage bit (symmetry x) = symmetry (stage bit x))
    (x : S) : continuationCount accept stages (symmetry x) = continuationCount accept stages x := by
  induction stages generalizing x with
  | nil => simp only [continuationCount, terminal]
  | cons stage rest ih =>
    have here := commutes stage (List.mem_cons_self)
    have later t ht := commutes t (List.mem_cons_of_mem _ ht)
    simp only [continuationCount, here, ih later]

private def continuationWords {S : Type*} (accept : S → Bool) :
    List (Bool → Equiv.Perm S) → S → List (List Bool)
  | [], x => if accept x then [[]] else []
  | stage :: rest, x =>
    (continuationWords accept rest (stage false x)).map (false :: ·) ++
      (continuationWords accept rest (stage true x)).map (true :: ·)

private theorem continuationWords_length {S : Type*} (accept : S → Bool)
    (stages : List (Bool → Equiv.Perm S)) (x : S) :
    (continuationWords accept stages x).length = continuationCount accept stages x := by
  induction stages generalizing x with
  | nil => cases h : accept x <;> simp [continuationWords, continuationCount, h]
  | cons stage rest ih => simp [continuationWords, continuationCount, ih]

private theorem continuationWords_nodup {S : Type*} (accept : S → Bool)
    (stages : List (Bool → Equiv.Perm S)) (x : S) :
    (continuationWords accept stages x).Nodup := by
  induction stages generalizing x with
  | nil => cases h : accept x <;> simp [continuationWords, h]
  | cons stage rest ih =>
    rw [continuationWords, List.nodup_append']
    refine ⟨(ih _).map (fun _ _ h => (List.cons.inj h).2),
      (ih _).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro word hoff hon
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hoff
    obtain ⟨_, _, he⟩ := List.mem_map.mp hon
    exact Bool.noConfusion (List.cons.inj he).1

/-- The backward count measures the set of actual words, including words
that have the same action on the given input. -/
theorem continuationCount_eq_words {n : Nat} {S : Type*}
    (action : (Fin n × Fin n) → Equiv.Perm S) (stages : List (SwapOptions n))
    (accept : S → Bool) (input : S) :
    ∃ words : Finset (List Bool),
      (∀ word, word ∈ words ↔ word.length = stages.length ∧
        accept (eval action (chosenSwaps stages word) input) = true) ∧
      words.card = continuationCount accept (stages.map fun stage b => eval action (stage b)) input := by
  classical
  let steps := stages.map fun stage b => eval action (stage b)
  refine ⟨(continuationWords accept steps input).toFinset, ?_, ?_⟩
  · intro word
    rw [List.mem_toFinset]
    dsimp only [steps]
    induction stages generalizing word input with
    | nil => cases word <;> cases h : accept input <;> simp [continuationWords, chosenSwaps, h]
    | cons stage rest ih =>
      cases word with
      | nil => simp [continuationWords]
      | cons bit word =>
        cases bit <;> simp [continuationWords, ih, eval_chosenSwaps_cons]
  · rw [List.toFinset_card_of_nodup (continuationWords_nodup accept steps input),
      continuationWords_length]

/-- The two binary masks retain the first group and distinguish its palette.
The four remaining colors do not enter the terminal test. -/
def firstPaletteState (x : Fin 24 → Color) : BitVec 24 × BitVec 24 :=
  (pack (firstFlag ∘ x), pack (isColor 0 ∘ x))

def firstPaletteTerminal (x : BitVec 24 × BitVec 24) : Bool :=
  (x.1 == 255#24) && (badPaletteMasks 0).contains x.2.toNat

theorem firstPaletteState_eval (swaps : List (Fin 24 × Fin 24)) (x : Fin 24 → Color) :
    firstPaletteState (eval colorSwap swaps x) =
      (eval bitSwap swaps (firstPaletteState x).1, eval bitSwap swaps (firstPaletteState x).2) := by
  simp only [firstPaletteState, packing_commutes]

/-- The same word can be checked on the two masks as on the full coloring. -/
theorem firstPaletteTerminal_eval (stages : List (SwapOptions 24)) (word : List Bool)
    (x : Fin 24 → Color) :
    firstPaletteTerminal (firstPaletteState (eval colorSwap (chosenSwaps stages word) x)) =
      ((eval bitSwap (chosenSwaps stages word) (firstPaletteState x).1 == 255#24) &&
        (badPaletteMasks 0).contains
          (eval bitSwap (chosenSwaps stages word) (firstPaletteState x).2).toNat) := by
  rw [firstPaletteState_eval]
  rfl

/-- A sparse table represents the sum of the weights at each state. Equal
states may be aggregated after a step without affecting later counts. -/
def sparseCount {S : Type*} [DecidableEq S] (table : List (S × Nat)) (x : S) : Nat :=
  (table.map fun (y, weight) => if y = x then weight else 0).sum

def sparsePull {S : Type*} (step : Equiv.Perm S) (table : List (S × Nat)) : List (S × Nat) :=
  table.map fun (x, weight) => (step.symm x, weight)

theorem sparseCount_pull {S : Type*} [DecidableEq S]
    (step : Equiv.Perm S) (table : List (S × Nat)) (x : S) :
    sparseCount (sparsePull step table) x = sparseCount table (step x) := by
  unfold sparseCount sparsePull
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  obtain ⟨y, weight⟩ := row
  simp only [Function.comp_apply, Equiv.symm_apply_eq]

theorem sparseCount_step {S : Type*} [DecidableEq S] (stage : Bool → Equiv.Perm S)
    (table : List (S × Nat)) (x : S) :
    sparseCount (sparsePull (stage false) table ++ sparsePull (stage true) table) x =
      sparseCount table (stage false x) + sparseCount table (stage true x) := by
  rw [show ∀ a b : List (S × Nat), sparseCount (a ++ b) x = sparseCount a x + sparseCount b x
    from fun a b => by simp only [sparseCount, List.map_append, List.sum_append]]
  rw [sparseCount_pull, sparseCount_pull]

/-- As long as a preferred route exists, make only preferred routes
eligible. With zero preferred routes, all successful routes are eligible. -/
@[expose] def eligibleCount (total bad totalLabel badLabel : Nat) : Nat × Nat :=
  if bad = total then (total, totalLabel) else (total - bad, totalLabel - badLabel)

theorem eligibleCount_eq_card {I : Type*} (routes : Finset I)
    (bad label : I → Bool) :
    let badRoutes := routes.filter fun r => bad r = true
    let goodRoutes := routes.filter fun r => bad r = false
    let eligible := if goodRoutes.Nonempty then goodRoutes else routes
    eligibleCount routes.card badRoutes.card
        (routes.filter fun r => label r = true).card
        (badRoutes.filter fun r => label r = true).card =
      (eligible.card, (eligible.filter fun r => label r = true).card) := by
  classical
  dsimp only
  let good := routes.filter fun r => bad r = false
  let badSet := routes.filter fun r => bad r = true
  have hsplit (s : Finset I) :
      (s.filter fun r => bad r = true).card + (s.filter fun r => bad r = false).card =
        s.card := by
    simpa only [Bool.not_eq_true] using s.card_filter_add_card_filter_not (fun r => bad r = true)
  have hm : badSet.card + good.card = routes.card := hsplit routes
  let eligible := if good.Nonempty then good else routes
  change eligibleCount routes.card badSet.card (routes.filter fun r => label r = true).card
    (badSet.filter fun r => label r = true).card =
    (eligible.card, (eligible.filter fun r => label r = true).card)
  unfold eligibleCount
  by_cases h : good.Nonempty
  · have hp : 0 < good.card := card_pos.mpr h
    have hn : badSet.card ≠ routes.card := by omega
    simp only [eligible, h, hn, ↓reduceIte, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    have hl := hsplit (routes.filter fun r => label r = true)
    simp only [filter_filter] at hl
    simp only [good, badSet, filter_filter]
    have hbad : (routes.filter fun r => label r = true ∧ bad r = true) =
        (routes.filter fun r => bad r = true ∧ label r = true) := by
      ext r
      simp only [mem_filter, and_comm (a := label r = true) (b := bad r = true)]
    have hgood : (routes.filter fun r => label r = true ∧ bad r = false) =
        (routes.filter fun r => bad r = false ∧ label r = true) := by
      ext r
      simp only [mem_filter, and_comm (a := label r = true) (b := bad r = false)]
    rw [hbad, hgood] at hl
    omega
  · have hz : good.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    have he : badSet.card = routes.card := by omega
    simp only [eligible, h, he, ↓reduceIte]

/-- Coarse counts supply the baseline for every palette. The backward
colored-state pass only needs to supply corrections where a bad word
actually exists. -/
theorem sum_eligibility_eq_baseline_add_sparse {A P : Type*} [Fintype A] [Fintype P]
    (weight : A → ℤ) (total totalLabel : A → Nat) (bad badLabel : A → P → Nat)
    (observe : Nat × Nat → ℤ) (zeroLabel : ∀ a p, bad a p = 0 → badLabel a p = 0) :
    (∑ a : A, ∑ p : P, weight a *
      observe (eligibleCount (total a) (bad a p) (totalLabel a) (badLabel a p))) =
    (Fintype.card P : ℤ) * (∑ a : A, weight a * observe (total a, totalLabel a)) +
      ∑ a : A, ∑ p ∈ univ with bad a p ≠ 0, weight a *
        (observe (eligibleCount (total a) (bad a p) (totalLabel a) (badLabel a p)) -
          observe (total a, totalLabel a)) := by
  classical
  let original (a : A) (p : P) :=
    weight a * observe (eligibleCount (total a) (bad a p) (totalLabel a) (badLabel a p))
  let base (a : A) := weight a * observe (total a, totalLabel a)
  have hdiff (a : A) (p : P) : original a p - base a =
      if bad a p ≠ 0 then original a p - base a else 0 := by
    by_cases h : bad a p = 0
    · simp only [h, zeroLabel a p h, original, base, eligibleCount, Nat.sub_zero,
        ne_eq, not_true_eq_false, ↓reduceIte]
      split <;> simp
    · simp [h]
  change (∑ a : A, ∑ p : P, original a p) = _
  calc
    _ = ∑ a : A, ∑ p : P, (base a + (original a p - base a)) := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      have inner (a : A) :
          (∑ p : P, (base a + (original a p - base a))) =
          (Fintype.card P : ℤ) * base a +
            ∑ p ∈ univ with bad a p ≠ 0, (original a p - base a) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_filter]
        exact congrArg ((Fintype.card P : ℤ) * base a + ·)
          (sum_congr rfl fun p _ => hdiff a p)
      simp only [inner, sum_add_distrib, mul_sum, original, base, mul_sub]

end Rubik.Cube.Slotnet61.Lookahead
