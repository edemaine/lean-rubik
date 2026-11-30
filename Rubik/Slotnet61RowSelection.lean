module

public import Rubik.ColumnConditionalExpectation
public import Rubik.Slotnet61HeavyColumns
import Mathlib.Tactic

/-! Derandomize the three sparse stages. Each column event reads only its own
permutation and those of the rows in its block. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset ColumnConditionalExpectation

def rareRateRat (stage : Fin 61) : ℚ :=
  if stage = 0 then 10511 / 735471 else
  if stage = 1 then 483 / 735471 else
  if stage = 31 then 722 / 12870 else 0

theorem rareRateRat_cast (stage : Fin 61) : (rareRateRat stage : ℝ) = rareRate stage := by
  unfold rareRateRat rareRate
  split_ifs <;> norm_num

theorem rareRateRat_nonneg (stage : Fin 61) : 0 ≤ rareRateRat stage := by
  unfold rareRateRat
  split_ifs <;> norm_num

def pairChoices {m : ℕ} (r c : Fin m) (a b : EvenWires) : Fin m → EvenWires :=
  Function.update (Function.update (fun _ => 1) c b) r a

/-- A table of the rare decision for one orbit and two local permutations. -/
noncomputable def pairBit {m : ℕ} (stage : Fin 61) (scramble : List (Move m))
    (r c : Fin m) (b a : EvenWires) : Bool :=
  rareBit stage (reachableColoring c.succ r.succ (scramble ++ sampleRows (pairChoices r c a b)))

private theorem pairBit_spec {m : ℕ} (stage : Fin 61) (scramble : List (Move m))
    (r c : Fin m) (hrc : r ≠ c) (b : EvenWires) :
    ((univ.filter fun a => pairBit stage scramble r c b a).card : ℝ) ≤
      rareRate stage * Fintype.card EvenWires ∧
    ∀ p : Fin m → EvenWires, p c = b →
      rareBit stage (reachableColoring c.succ r.succ (scramble ++ sampleRows p)) =
        pairBit stage scramble r c b (p r) := by
  obtain ⟨test, htest, hagree⟩ := rareBit_given_column stage r c hrc
    (execute scramble solved) (reachableColoring c.succ r.succ scramble) rfl b
  have heq (p : Fin m → EvenWires) (hp : p c = b) :
      rareBit stage (reachableColoring c.succ r.succ (scramble ++ sampleRows p)) = test (p r) := by
    apply hagree p hp
    change faceIndex ∘ orbitColor c.succ r.succ (execute (scramble ++ sampleRows p) solved) = _
    have hcat : execute (scramble ++ sampleRows p) solved =
        execute (sampleRows p) (execute scramble solved) := by
      unfold execute
      rw [eval_append]
      rfl
    rw [hcat]
  have hpair : pairBit stage scramble r c b = test := by
    funext a
    unfold pairBit
    rw [heq (pairChoices r c a b) (by simp [pairChoices, hrc.symm])]
    simp [pairChoices]
  exact ⟨hpair ▸ htest, fun p hp => by rw [hpair, heq p hp]⟩

theorem pairBit_eq {m : ℕ} (stage : Fin 61) (scramble : List (Move m))
    (r c : Fin m) (hrc : r ≠ c) (p : Fin m → EvenWires) :
    rareBit stage (reachableColoring c.succ r.succ (scramble ++ sampleRows p)) =
      pairBit stage scramble r c (p c) (p r) :=
  (pairBit_spec stage scramble r c hrc (p c)).2 p rfl

theorem mean_pairFactor_le {m : ℕ} (stage : Fin 61) (scramble : List (Move m))
    (r c : Fin m) (hrc : r ≠ c) (b : EvenWires) :
    mean (fun a => if pairBit stage scramble r c b a then (17 / 16 : ℚ) else 1) ≤
      1 + rareRateRat stage / 16 := by
  let test := pairBit stage scramble r c b
  have hn : 0 < (Fintype.card EvenWires : ℚ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card EvenWires)
  have hcnt : ((univ.filter fun a => test a).card : ℚ) ≤ rareRateRat stage * Fintype.card EvenWires := by
    have h := (pairBit_spec stage scramble r c hrc b).1
    rw [← rareRateRat_cast] at h
    exact_mod_cast h
  change mean (fun a => if test a then (17 / 16 : ℚ) else 1) ≤ _
  have he (a : EvenWires) : (if test a then (17 / 16 : ℚ) else 1) =
      1 + (if test a then (1 / 16 : ℚ) else 0) := by split <;> norm_num
  simp_rw [he]
  unfold mean
  rw [sum_add_distrib, sum_ite]
  simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, card_univ]
  apply (div_le_iff₀ hn).mpr
  linarith

noncomputable def rowEvent {m : ℕ} (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (col : Fin m) : Event (Fin m) EvenWires where
  column := col
  rows := rows
  factor r b a := if pairBit stage scramble r col b a then 17 / 16 else 1
  unset := 1 + rareRateRat stage / 16
  scale := rows.card / (17 / 16 : ℚ) ^ substripLimit stage u

theorem rowEvent_wellFormed {m : ℕ} (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (col : Fin m) (hc : col ∉ rows) :
    (rowEvent stage u scramble rows col).WellFormed ∧
      (rowEvent stage u scramble rows col).AverageBound := by
  have hr := rareRateRat_nonneg stage
  refine ⟨⟨hc, by dsimp [rowEvent]; positivity, by dsimp [rowEvent]; positivity, ?_⟩, ?_⟩
  · intro r a b
    dsimp [rowEvent]
    split <;> norm_num
  · intro r hr' b
    exact mean_pairFactor_le stage scramble r col (fun h => hc (h ▸ hr')) b

theorem rowEvent_initial_le {m : ℕ} (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (col : Fin m) (hlen : rows.card ≤ substripWidth stage u) :
    (rowEvent stage u scramble rows col).estimate (fun _ => none) ≤
      rows.card * (15 / 16 : ℚ) ^ u := by
  rw [Event.estimate_empty]
  dsimp [rowEvent]
  have h :
      (1 + rareRateRat stage / 16) ^ rows.card / (17 / 16 : ℚ) ^ substripLimit stage u ≤
        (15 / 16 : ℚ) ^ u := by
    have hreal := rarity_decay stage u rows.card hlen
    rw [← rareRateRat_cast] at hreal
    have he : (1 : ℝ) + (17 / 16 - 1) * (rareRateRat stage : ℝ) =
        1 + (rareRateRat stage : ℝ) / 16 := by ring
    rw [he] at hreal
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hreal
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The estimate of a fully assigned event pays for an overweight column. -/
theorem rowEvent_pays {m : ℕ} (stage : Fin 61) (u : ℕ) (scramble : List (Move m))
    (rows : Finset (Fin m)) (col : Fin m) (hc : col ∉ rows) (p : Fin m → EvenWires) :
    (if substripLimit stage u < (rows.filter fun r =>
      rareBit stage (reachableColoring col.succ r.succ (scramble ++ sampleRows p))).card
      then (rows.card : ℚ) else 0) ≤ (rowEvent stage u scramble rows col).estimate (some ∘ p) := by
  let test (r : Fin m) := rareBit stage (reachableColoring col.succ r.succ (scramble ++ sampleRows p))
  have hprod :
      (∏ r ∈ rows, (rowEvent stage u scramble rows col).factor r (p col) (p r)) =
        (17 / 16 : ℚ) ^ (rows.filter fun r => test r).card := by
    calc
      _ = ∏ r ∈ rows, if test r then (17 / 16 : ℚ) else 1 := by
        apply prod_congr rfl
        intro r hr
        dsimp [rowEvent, test]
        rw [← pairBit_eq stage scramble r col (fun h => hc (h ▸ hr)) p]
      _ = _ := by rw [prod_ite]; simp [div_pow]
  rw [Event.estimate_full]
  change _ ≤ (rowEvent stage u scramble rows col).scale *
    ∏ r ∈ rows, (rowEvent stage u scramble rows col).factor r (p col) (p r)
  rw [hprod]
  change (if substripLimit stage u < (rows.filter fun r => test r).card then (rows.card : ℚ) else 0) ≤
    rows.card / (17 / 16 : ℚ) ^ substripLimit stage u * (17 / 16 : ℚ) ^ (rows.filter fun r => test r).card
  split
  · rename_i h
    rw [div_mul_eq_mul_div, mul_div_assoc]
    have hd : 0 < (17 / 16 : ℚ) ^ substripLimit stage u := by positivity
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 17 / 16) h.le
    have hone : (1 : ℚ) ≤ (17 / 16 : ℚ) ^ (rows.filter fun r => test r).card /
        (17 / 16 : ℚ) ^ substripLimit stage u :=
      (le_div_iff₀ hd).mpr (by simpa only [one_mul] using hpow)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      hone (show (0 : ℚ) ≤ rows.card by positivity)
  · positivity

/-- A nonempty row block and its outside columns in one stage. -/
structure SelectionBlock (m : ℕ) where
  stage : Fin 61
  rows : Finset (Fin m)
  columns : List (Fin m)

namespace SelectionBlock

variable {m : ℕ}

def Valid (u : ℕ) (b : SelectionBlock m) : Prop :=
  b.rows.Nonempty ∧ b.rows.card ≤ substripWidth b.stage u ∧ ∀ c ∈ b.columns, c ∉ b.rows

noncomputable def events (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m)) :
    List (Event (Fin m) EvenWires) :=
  blocks.flatMap fun b => b.columns.map (rowEvent b.stage u scramble b.rows)

noncomputable def overweight (u : ℕ) (scramble : List (Move m)) (b : SelectionBlock m)
    (p : Fin m → EvenWires) (c : Fin m) : ℚ :=
  if substripLimit b.stage u < (b.rows.filter fun r =>
    rareBit b.stage (reachableColoring c.succ r.succ (scramble ++ sampleRows p))).card
  then b.rows.card else 0

noncomputable def chooseRows (alphabet : List EvenWires) (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) : Fin m → EvenWires :=
  assignment alphabet 1 (events u scramble blocks) (List.finRange m)

private theorem sum_map_le {B R : Type*} [AddCommMonoid R] [Preorder R] [AddLeftMono R]
    (bs : List B) (f g : B → R) (h : ∀ b ∈ bs, f b ≤ g b) :
    (bs.map f).sum ≤ (bs.map g).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h b (by simp)) (ih fun d hd => h d (by simp [hd]))

private theorem total_events (u : ℕ) (scramble : List (Move m))
    (blocks : List (SelectionBlock m)) (p : Fin m → Option EvenWires) :
    total (events u scramble blocks) p =
      (blocks.map fun b => (b.columns.map fun c =>
        (rowEvent b.stage u scramble b.rows c).estimate p).sum).sum := by
  simp [total, events, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def]

/-- The deterministic choice keeps the same aggregate overweight budget
as the independent random choices. -/
theorem overweight_chooseRows_le (alphabet : List EvenWires) (hall : ∀ a, a ∈ alphabet)
    (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hb : ∀ b ∈ blocks, b.Valid u) :
    let p := chooseRows alphabet u scramble blocks
    (blocks.map fun b => (b.columns.map (fun c => overweight u scramble b p c)).sum).sum ≤
      (blocks.map fun b => (b.rows.card : ℚ) * b.columns.length).sum * (15 / 16 : ℚ) ^ u := by
  dsimp only
  let p := chooseRows alphabet u scramble blocks
  have he : ∀ e ∈ events u scramble blocks, e.WellFormed ∧ e.AverageBound := by
    intro e h
    obtain ⟨b, hB, he'⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he'
    exact rowEvent_wellFormed b.stage u scramble b.rows c ((hb b hB).2.2 c hc)
  calc
    _ ≤ total (events u scramble blocks) (some ∘ p) := by
      rw [total_events]
      apply sum_map_le
      intro b hB
      apply sum_map_le
      intro c hc
      exact rowEvent_pays b.stage u scramble b.rows c ((hb b hB).2.2 c hc) p
    _ ≤ total (events u scramble blocks) (fun _ => none) :=
      assignment_le alphabet 1 hall _ he _ List.mem_finRange
    _ ≤ _ := by
      rw [total_events, ← List.sum_map_mul_right]
      apply sum_map_le
      intro b hB
      calc
        _ ≤ (b.columns.map fun _ => (b.rows.card : ℚ) * (15 / 16 : ℚ) ^ u).sum := by
          apply sum_map_le
          intro c _
          exact rowEvent_initial_le b.stage u scramble b.rows c (hb b hB).2.1
        _ = _ := by simp [nsmul_eq_mul]; ring

/-- With an incidence list per depth, each column event is visited once
per row and once at its column. -/
theorem visits_events_eq (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (hb : ∀ b ∈ blocks, b.Valid u) :
    visits (events u scramble blocks) =
      (blocks.map fun b => b.columns.length * (b.rows.card + 1)).sum := by
  rw [visits_eq]
  · simp [events, List.flatMap_def, List.map_flatten, List.sum_flatten,
      List.map_map, Function.comp_def, rowEvent]
  · intro e h
    obtain ⟨b, hB, he'⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he'
    exact (hb b hB).2.2 c hc

/-- Each stage partitions at most `m` rows into blocks. With at most
`m` columns per block, the incidence cost is quadratic. -/
theorem visits_events_le (u : ℕ) (scramble : List (Move m)) (blocks : List (SelectionBlock m))
    (stages : ℕ) (hb : ∀ b ∈ blocks, b.Valid u)
    (hcols : ∀ b ∈ blocks, b.columns.length ≤ m)
    (hrows : (blocks.map fun b => b.rows.card).sum ≤ stages * m) :
    visits (events u scramble blocks) ≤ 2 * stages * m ^ 2 := by
  rw [visits_events_eq u scramble blocks hb]
  calc
    _ ≤ (blocks.map fun b => (2 * m) * b.rows.card).sum := by
      apply sum_map_le
      intro b hB
      have hpos := card_pos.mpr (hb b hB).1
      apply (Nat.mul_le_mul (hcols b hB) (show b.rows.card + 1 ≤ 2 * b.rows.card by omega)).trans_eq
      ring
    _ = (2 * m) * (blocks.map fun b => b.rows.card).sum := List.sum_map_mul_left _ _ _
    _ ≤ (2 * m) * (stages * m) := Nat.mul_le_mul_left _ hrows
    _ = _ := by ring

end SelectionBlock

end Rubik.Cube.Slotnet61
