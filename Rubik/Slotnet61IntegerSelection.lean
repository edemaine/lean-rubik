module

public import Rubik.Slotnet61IntegerScores
public import Rubik.Slotnet61GridSelection
public import Rubik.ColumnScoresRAM
import Mathlib.Tactic

/-! The integer scores select exactly the same permutations as the rational
specification, and both the sums and the number of terms admit grid-wide bounds. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores

open ColumnConditionalExpectation

structure Entry (m : ℕ) where
  stage : Fin 61
  rows : Finset (Fin m)
  column : Fin m

variable {m : ℕ}

noncomputable def Entry.event (e : Entry m) (u : ℕ) (scramble : List (Move m)) : Event (Fin m) EvenWires :=
  rowEvent e.stage u scramble e.rows e.column

def entries (blocks : List (SelectionBlock m)) : List (Entry m) :=
  blocks.flatMap fun b => b.columns.map fun c => ⟨b.stage, b.rows, c⟩

theorem entries_events (blocks : List (SelectionBlock m)) (u : ℕ) (scramble : List (Move m)) :
    (entries blocks).map (fun e => e.event u scramble) = SelectionBlock.events u scramble blocks := by
  simp only [entries, List.map_flatMap, List.map_map, Function.comp_def,
    SelectionBlock.events, Entry.event]

def Entry.touched (e : Entry m) (j : Fin m) : Bool :=
  decide (j = e.column ∨ j ∈ e.rows)

def adjacent (blocks : List (SelectionBlock m)) (j : Fin m) : List (Entry m) :=
  (entries blocks).filter (·.touched j)

theorem adjacent_events (blocks : List (SelectionBlock m)) (u : ℕ)
    (scramble : List (Move m)) (j : Fin m) :
    (adjacent blocks j).map (fun e => e.event u scramble) =
      incident (SelectionBlock.events u scramble blocks) j := by
  rw [← entries_events, incident, List.filter_map]
  simp only [adjacent, Entry.touched, Function.comp_def, Event.support, Finset.mem_insert,
    Entry.event, rowEvent]

private theorem entry_exponent (u : ℕ) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (e : Entry m) (he : e ∈ entries blocks) :
    e.rows.card + substripLimit e.stage u ≤ 11440 * u := by
  obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
  exact block_exponent_le _ _ _ (hv b hb).2.1

noncomputable def incidentScore (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (j : Fin m) (p : Fin m → Option EvenWires) : ℕ :=
  ((adjacent blocks j).map fun e => score (11440 * u) e.stage u scramble e.rows e.column p).sum

theorem incidentScore_cast (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (j : Fin m) (p : Fin m → Option EvenWires) :
    (incidentScore u scramble blocks j p : ℚ) =
      denominator (11440 * u) * total (incident (SelectionBlock.events u scramble blocks) j) p := by
  rw [← adjacent_events, total, List.map_map, ← List.sum_map_mul_left, incidentScore, Nat.cast_list_sum,
    List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  exact score_cast _ _ _ _ _ _ _
    (entry_exponent u blocks hv e (List.mem_of_mem_filter he))

private theorem argmin_eq_of_lt {A R S : Type*} [LinearOrder R] [LinearOrder S]
    (f : A → R) (g : A → S) (h : ∀ a b, f a < f b ↔ g a < g b) (xs : List A) :
    xs.argmin f = xs.argmin g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.argmin_cons, List.argmin_cons, ← ih]
    cases xs.argmin f with
    | none => rfl
    | some c =>
      change (if f c < f a then some c else some a) = (if g c < g a then some c else some a)
      simp only [h c a]

noncomputable def choose (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (j : Fin m) (p : Fin m → Option EvenWires) (alphabet : List EvenWires) : EvenWires :=
  (alphabet.argmin fun a => incidentScore u scramble blocks j (Function.update p j (some a))).getD 1

theorem choose_eq (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (j : Fin m) (p : Fin m → Option EvenWires)
    (alphabet : List EvenWires) :
    choose u scramble blocks j p alphabet =
      bestChoice alphabet 1 (SelectionBlock.events u scramble blocks) p j := by
  unfold choose bestChoice
  congr 1
  apply argmin_eq_of_lt
  intro a b
  have hD : 0 < (denominator (11440 * u) : ℚ) := by
    change 0 < ((letters * den ^ (11440 * u) : ℕ) : ℚ)
    push_cast
    have h₁ : 0 < (letters : ℚ) := by rw [letters_eq]; exact_mod_cast Fintype.card_pos
    have h₂ : 0 < (den : ℚ) := by exact_mod_cast den_pos
    positivity
  rw [← Nat.cast_lt (α := ℚ), incidentScore_cast _ _ _ hv, incidentScore_cast _ _ _ hv]
  exact mul_lt_mul_iff_of_pos_left hD

noncomputable def assignment (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) (alphabet : List EvenWires) : Fin m → EvenWires :=
  let commit (p : Fin m → Option EvenWires) (j : Fin m) :=
    if (p j).isSome then p else Function.update p j (some (choose u scramble blocks j p alphabet))
  fun j => ((List.finRange m).foldl commit (fun _ => none) j).getD 1

theorem assignment_eq (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hv : ∀ b ∈ blocks, b.Valid u) (alphabet : List EvenWires) :
    assignment u scramble blocks alphabet = SelectionBlock.chooseRows alphabet u scramble blocks := by
  unfold assignment SelectionBlock.chooseRows ColumnConditionalExpectation.assignment
  simp only [choose_eq u scramble blocks hv]
  rfl

theorem assignment_grid_budget {u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (scramble : List (Move m)) :
    let p := assignment u scramble (gridSelection u W D) (Finset.univ : Finset EvenWires).toList
    ((sampleRows p).length : ℝ) +
      (compileGrid u W D (choicesFor (scramble ++ sampleRows p))).length ≤ gridBudget m u W := by
  dsimp only
  rw [assignment_eq _ _ _ (fun b hb => (gridSelection_valid D hb).1)]
  exact greedyGridRows_budget hu hW D scramble

theorem adjacent_length (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) (j : Fin m) :
    (adjacent blocks j).length = (incident (SelectionBlock.events u scramble blocks) j).length := by
  rw [← adjacent_events, List.length_map]

/-- One term per hypothetical column letter is enough for each event and trial.
The number of candidate choices equals the number of column letters. -/
def trialTerms (blocks : List (SelectionBlock m)) : ℕ :=
  ∑ j : Fin m, letters * (letters * (adjacent blocks j).length)

theorem gridTrialTerms_le {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) :
    trialTerms (gridSelection u W D) ≤ 6 * letters ^ 2 * m ^ 2 := by
  simp only [trialTerms, adjacent_length u scramble, ← Finset.mul_sum]
  change letters * (letters * visits (SelectionBlock.events u scramble (gridSelection u W D))) ≤ _
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (gridSelection_visits_le hu D scramble))).trans_eq ?_
  ring

theorem incidentScore_le {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) :
    incidentScore u scramble (gridSelection u W D) j p ≤
      6 * m ^ 3 * letters * (2 * den) ^ (11440 * u) := by
  let blocks := gridSelection u W D
  let maxScore := m * letters * (2 * den) ^ (11440 * u)
  have hlen : (adjacent blocks j).length ≤ 6 * m ^ 2 := by
    rw [adjacent_length u scramble]
    refine (Finset.single_le_sum (f := fun k =>
      (incident (SelectionBlock.events u scramble blocks) k).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (gridSelection_visits_le hu D scramble)
  calc
    _ ≤ ((adjacent blocks j).map fun _ => maxScore).sum := by
      apply List.sum_le_sum
      intro e he
      have hb := entry_exponent u blocks (fun b hb => (gridSelection_valid D hb).1)
        e (List.mem_of_mem_filter he)
      exact (score_le _ _ _ _ _ _ _ hb).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          ((Finset.card_le_univ e.rows).trans_eq (Fintype.card_fin m))))
    _ = (adjacent blocks j).length * maxScore := by
      change (List.map (Function.const _ maxScore) (adjacent blocks j)).sum = _
      rw [List.map_const, List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    _ ≤ (6 * m ^ 2) * maxScore := Nat.mul_le_mul_right _ hlen
    _ = _ := by dsimp [maxScore]; ring

/-- A single word holds a complete trial score. Its width is logarithmic when
the width unit is logarithmic. The constant also accommodates the alphabet. -/
def scoreWordWidth (m u : ℕ) : ℕ :=
  84 + 3 * (Nat.log2 (m + 1) + 1) + 44 * (11440 * u)

theorem incidentScore_fits {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (scramble : List (Move m)) (j : Fin m) (p : Fin m → Option EvenWires) :
    Cslib.WordRAM.Fits (scoreWordWidth m u) (incidentScore u scramble (gridSelection u W D) j p) := by
  have ha : 6 * letters < 2 ^ 84 := by norm_num [letters, Nat.factorial]
  let l := Nat.log2 (m + 1) + 1
  have hm : m ≤ 2 ^ l :=
    le_of_lt ((Nat.lt_succ_self m).trans ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)))
  have hd : 2 * den ≤ 2 ^ 44 := by norm_num [den]
  change incidentScore u scramble (gridSelection u W D) j p < 2 ^ scoreWordWidth m u
  apply (incidentScore_le hu D scramble j p).trans_lt
  calc
    _ = (6 * letters) * m ^ 3 * (2 * den) ^ (11440 * u) := by ring
    _ ≤ (6 * letters) * (2 ^ l) ^ 3 * (2 ^ 44) ^ (11440 * u) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)) (Nat.pow_le_pow_left hd _)
    _ < 2 ^ 84 * (2 ^ l) ^ 3 * (2 ^ 44) ^ (11440 * u) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ha (by positivity)) (by positivity)
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, Nat.mul_comm l]
      rfl

end Rubik.Cube.Slotnet61.IntegerScores
