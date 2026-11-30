module

public import Rubik.Slotnet61TrialRAM
public import Rubik.ColumnTrialWeightsRAM
import Mathlib.Tactic

/-! Fill the weights of a trial from the current assignments. The cache
pointer, old factor and candidate factor are fixed when the trial is laid out. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open Cslib.WordRAM

def choiceCode (rank : EvenWires ≃ Fin letters) (p : Option EvenWires) : ℕ :=
  p.elim letters fun a => (rank a).val

private theorem scaled_letter {A : Type*} [DecidableEq A] (q : ℕ) (rank : A ↪ Fin q)
    (weight : ℕ) (p : Option A) (c : A) :
    ColumnTrialWeightsRAM.scaled q (p.elim q (fun a => (rank a).val)) (rank c).val weight =
      letterWeight q weight p c := by
  cases p with
  | none =>
    simp only [ColumnTrialWeightsRAM.scaled, letterWeight, Option.elim_none,
      ite_true, Nat.mul_one]
  | some a =>
    have hn := (rank a).isLt.ne
    have hh : (rank a).val = (rank c).val ↔ c = a := by
      constructor
      · intro h
        exact (rank.injective (Fin.ext h)).symm
      · rintro rfl
        rfl
    simp only [Option.elim_some, ColumnTrialWeightsRAM.scaled, letterWeight,
      ite_eq_right hn, hh]
    by_cases h : c = a <;> simp only [h, ite_true, ite_false, Nat.mul_zero]

theorem scaled_eq_letterWeight (rank : EvenWires ≃ Fin letters)
    (weight : ℕ) (p : Option EvenWires) (c : EvenWires) :
    ColumnTrialWeightsRAM.scaled letters (choiceCode rank p) (rank c).val weight =
      letterWeight letters weight p c :=
  scaled_letter letters rank.toEmbedding weight p c

variable {m : ℕ}

def Entry.columnForTrial (e : Entry m) (j : Fin m) (p : Fin m → Option EvenWires)
    (a : EvenWires) : Option EvenWires :=
  if e.column = j then some a else p e.column

theorem Entry.trial_weight (e : Entry m) (u : ℕ) (scramble : List (Move m)) (j : Fin m)
    (p : Fin m → Option EvenWires) (a c : EvenWires) (rank : EvenWires ≃ Fin letters) :
    (e.trial u scramble j p a c).weight =
      ColumnTrialWeightsRAM.scaled letters (choiceCode rank (e.columnForTrial j p a))
        (rank c).val (weight (11440 * u) e.rows.card (substripLimit e.stage u)) := by
  rw [scaled_eq_letterWeight]
  by_cases hc : e.column = j
  · simp only [Entry.trial, Entry.columnForTrial, ite_eq_left hc]
  · simp only [Entry.trial, Entry.columnForTrial, ite_eq_right hc]

def StaticTrial (mem : ℕ → ℕ) (src sel u : ℕ) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (rank : EvenWires ≃ Fin letters) (xs : List (Entry m × EvenWires)) : Prop :=
  ∀ i : Fin xs.length,
    let e := (xs.get i).1
    let c := (xs.get i).2
    let t := e.trial u scramble j p a c
    let addr := src + 4 * i.val
    let select := sel + 2 * i.val
    mem (mem addr) = product e.stage scramble e.rows e.column p c ∧
      mem (addr + 1) = t.divisor ∧ mem (addr + 2) = t.factor ∧
      mem (addr + 3) = weight (11440 * u) e.rows.card (substripLimit e.stage u) ∧
      mem (mem select) = choiceCode rank (e.columnForTrial j p a) ∧
      mem (select + 1) = (rank c).val

/-- Install a prepared trial from fixed factors and current column choices.
The pass traverses the same term list as the subsequent score scan. -/
theorem exec_trial_weights {W src sel u : ℕ} (x : Data 17) (scramble : List (Move m))
    (j : Fin m) (p : Fin m → Option EvenWires) (a : EvenWires)
    (rank : EvenWires ≃ Fin letters) (xs : List (Entry m × EvenWires))
    (hr : ColumnTrialWeightsRAM.Registers x src sel xs.length letters)
    (hc : x.regs ColumnTrialWeightsRAM.cursor = 0) (hstatic : StaticTrial x.mem src sel u scramble j p a rank xs)
    (hsel : sel + 2 * xs.length ≤ src) (hspace : Fits W (src + 4 * xs.length + 4))
    (hptr : ∀ i < xs.length, x.mem (sel + 2 * i) < src ∨ src + 4 * xs.length ≤ x.mem (sel + 2 * i))
    (haddr : ∀ i < xs.length, Fits W (x.mem (sel + 2 * i)))
    (hcache : ∀ i < xs.length, x.mem (src + 4 * i) < src ∨ src + 4 * xs.length ≤ x.mem (src + 4 * i))
    (hweight : ∀ i : Fin xs.length,
      let e := (xs.get i).1
      let c := (xs.get i).2
      Fits W (e.trial u scramble j p a c).weight) :
    ∃ y, ExecWithin W ColumnTrialWeightsRAM.code x y (20 * xs.length + 2) ∧
      PreparedTrial y.mem src u scramble j p a xs ∧
      ∀ v, (∀ i < xs.length, v ≠ src + 4 * i + 3) → y.mem v = x.mem v := by
  have hw (i : Fin xs.length) :
      ColumnTrialWeightsRAM.termWeight x.mem src sel letters i.val =
        ((xs.get i).1.trial u scramble j p a (xs.get i).2).weight := by
    obtain ⟨_, _, _, hb, hchosen, hcol⟩ := hstatic i
    dsimp only [ColumnTrialWeightsRAM.termWeight]
    rw [hb, hchosen, hcol]
    exact (Entry.trial_weight _ _ _ _ _ _ _ rank).symm
  obtain ⟨y, hy, hnew, hf⟩ := ColumnTrialWeightsRAM.exec x hr hc hsel hspace hptr haddr (by
    intro i hi
    change Fits W (ColumnTrialWeightsRAM.termWeight x.mem src sel letters (⟨i, hi⟩ : Fin xs.length).val)
    rw [hw]
    exact hweight ⟨i, hi⟩)
  refine ⟨y, hy, ?_, hf⟩
  intro i
  obtain ⟨hval, hdiv, hfac, _, _, _⟩ := hstatic i
  have h₀ : y.mem (src + 4 * i.val) = x.mem (src + 4 * i.val) :=
    hf _ (fun d _ => by omega)
  have h₁ : y.mem (src + 4 * i.val + 1) = x.mem (src + 4 * i.val + 1) :=
    hf _ (fun d _ => by omega)
  have h₂ : y.mem (src + 4 * i.val + 2) = x.mem (src + 4 * i.val + 2) :=
    hf _ (fun d _ => by omega)
  have hmem : y.mem (x.mem (src + 4 * i.val)) = x.mem (x.mem (src + 4 * i.val)) :=
    hf _ (fun d hd => by have := hcache i.val i.isLt; omega)
  exact ⟨by rw [h₀, hmem]; exact hval, h₁.trans hdiv, h₂.trans hfac, (hnew i.val i.isLt).trans (hw i)⟩

end Rubik.Cube.Slotnet61.IntegerScores
