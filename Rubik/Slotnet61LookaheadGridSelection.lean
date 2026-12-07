module

public import Rubik.Slotnet61GridSelection
public import Rubik.Slotnet61LookaheadSelection
public import Rubik.Slotnet61Incidences
import Mathlib.Tactic

/-! The sparse events used by the selector are exactly the costs of
oversized settings in the lookahead grid. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Slotnet59

set_option linter.concreteInstances false

variable [BlockBudget]

/-- A stage needs a tail estimate precisely when its cut excludes settings. -/
def selectionStages : List (Fin 61) :=
  (List.finRange 61).filter fun i => (parameters i).limit < (parameters i).width

theorem mem_selectionStages (i : Fin 61) :
    i ∈ selectionStages ↔ (parameters i).limit < (parameters i).width := by
  simp [selectionStages]

theorem selectionStages_nodup : selectionStages.Nodup :=
  (List.nodup_finRange _).filter _

theorem selectionStages_length : selectionStages.length ≤ 61 := by
  simpa [selectionStages] using List.length_filter_le
    (fun (i : Fin 61) => decide ((parameters i).limit < (parameters i).width)) (List.finRange 61)

def blocks {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : List (SelectionBlock m) :=
  gridSelectionFor selectionStages (fun i => blockWidth i u) W D

def events {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : List (Selection.Column m) :=
  (blocks u W D).flatMap fun b => b.columns.map fun c => ⟨b.stage, b.rows, c⟩

theorem block_stage {m u W : ℕ} {D : Finset (Fin m)} {b : SelectionBlock m}
    (hb : b ∈ blocks u W D) : b.stage ∈ selectionStages := by
  obtain ⟨pair, _, hp⟩ := List.mem_flatMap.mp hb
  obtain ⟨i, hi, hc⟩ := List.mem_flatMap.mp hp
  obtain ⟨_, _, _, rfl⟩ := chunk_mem_for hc
  exact hi

theorem events_valid {m u W : ℕ} (D : Finset (Fin m)) {e : Selection.Column m}
    (he : e ∈ events u W D) : e.Valid u := by
  obtain ⟨b, hb, hcol⟩ := List.mem_flatMap.mp he
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcol
  obtain ⟨⟨_, hw, hdis⟩, _⟩ := gridSelection_valid_for D hb
  exact ⟨hdis c hc, hw, (mem_selectionStages b.stage).mp (block_stage hb)⟩

/-- Each stage accounts for at most one event weight per ordered pair
of interior depths. -/
theorem events_mass_le {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) :
    ((events u W D).map fun e => (e.rows.card : ℚ)).sum ≤ 61 * (m : ℚ) ^ 2 := by
  let bs := blocks u W D
  have hlen (b : SelectionBlock m) (hb : b ∈ bs) :
      b.columns.length ≤ m := (gridSelection_valid_for D hb).2
  have hflat (xs : List (SelectionBlock m)) :
      ((xs.flatMap fun b => b.columns.map fun c => (Selection.Column.mk b.stage b.rows c)).map
        fun e => e.rows.card).sum =
      (xs.map fun b => b.columns.length * b.rows.card).sum := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, ih,
        List.map_cons, List.sum_cons]
      congr 1
      change (b.columns.map (Function.const _ b.rows.card)).sum = _
      rw [List.map_const, List.sum_replicate, Nat.nsmul_eq_mul]
  have hrows : (bs.map fun b => b.rows.card).sum = selectionStages.length * D.card :=
    gridSelection_rows_for selectionStages (fun i => blockWidth i u) (fun i _ => width_positive i hu) D
  have hn : ((events u W D).map fun e => e.rows.card).sum ≤ 61 * m ^ 2 := by
    change ((bs.flatMap _).map _).sum ≤ _
    rw [hflat]
    calc
      _ ≤ (bs.map fun b => m * b.rows.card).sum :=
        List.sum_le_sum fun b hb => Nat.mul_le_mul_right _ (hlen b hb)
      _ = selectionStages.length * (m * D.card) := by
        rw [List.sum_map_mul_left, hrows, Nat.mul_left_comm]
      _ ≤ 61 * m ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul selectionStages_length
          (Nat.mul_le_mul_left m ((card_le_univ D).trans_eq (Fintype.card_fin m)))
  have hcast (es : List (Selection.Column m)) :
      ((es.map fun e => (e.rows.card : ℚ)).sum) = (((es.map fun e => e.rows.card).sum : ℕ) : ℚ) := by
    induction es with
    | nil => simp
    | cons a es ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  rw [hcast, ← Nat.cast_pow, ← Nat.cast_ofNat (R := ℚ), ← Nat.cast_mul]
  exact (Nat.cast_le (α := ℚ)).mpr hn


def stripOverweight {m : ℕ} (u : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : ℕ :=
  ∑ i : Fin 61, overweightCost i u cols (choice (refinedStageAt i))
    (RowChunks.chunks (blockWidth i u) rows)

def gridOverweight {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : ℕ :=
  ((partitionStrips D W).map fun (rows, cols) => stripOverweight u rows cols choice).sum

private theorem overweight_dense {m u : ℕ} (i : Fin 61) (hi : i ∉ selectionStages)
    (rows cols : List (Fin (m + 1))) (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    overweightCost i u cols choice (RowChunks.chunks (blockWidth i u) rows) = 0 := by
  have hcut : blockWidth i u ≤ blockLimit i u :=
    Nat.mul_le_mul_right u (Nat.le_of_not_gt fun h => hi ((mem_selectionStages i).mpr h))
  unfold overweightCost
  apply List.sum_eq_zero_iff.mpr
  intro x hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  have hlen := (RowChunks.mem_chunks _ _ _ hb).2
  have hset (c : Fin (m + 1)) : (OneTurnStage.columnSetting b
      (fun col row => rareChoice i (choice col row)) c).card ≤ blockLimit i u :=
    (card_le_card (filter_subset _ _)).trans ((List.toFinset_card_le (l := b)).trans (hlen.trans hcut))
  simp [heavies, OneTurnStage.heavyColumns, fun c => Nat.not_lt_of_ge (hset c)]

private theorem stageOverweight_eq {m : ℕ} (i : Fin 61) (u : ℕ)
    (policy : RoutingPolicy) (scramble : List (Move m)) (p : Fin m → EvenWires)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) :
    ((chunkSelectionFor i (blockWidth i u) rows cols).map fun b =>
      (b.columns.map fun c => (Selection.Column.mk b.stage b.rows c).overweight policy u scramble p).sum).sum =
      (overweightCost i u cols (choicesFor policy (scramble ++ sampleRows p) (refinedStageAt i))
        (RowChunks.chunks (blockWidth i u) rows) : ℚ) := by
  let choice c r := rareChoice i (choicesFor policy (scramble ++ sampleRows p) (refinedStageAt i) c r)
  have he (b : SelectionBlock m) (hb : b ∈ chunkSelectionFor i (blockWidth i u) rows cols) :
      (fun c => (Selection.Column.mk b.stage b.rows c).overweight policy u scramble p) =
        columnMass b.rows (blockLimit i u) choice := by
    obtain ⟨_, _, _, rfl⟩ := chunk_mem_for hb
    rfl
  rw [List.map_congr_left (fun b hb => congrArg (fun f => (b.columns.map f).sum) (he b hb))]
  exact chunkSelection_columnMass i _ _ choice rows cols hr hr0 hc0

private theorem stripOverweight_eq {m : ℕ} (u : ℕ)
    (policy : RoutingPolicy) (scramble : List (Move m)) (p : Fin m → EvenWires)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) :
    ((selectionStages.flatMap fun i => chunkSelectionFor i (blockWidth i u) rows cols).map fun b =>
      (b.columns.map fun c => (Selection.Column.mk b.stage b.rows c).overweight policy u scramble p).sum).sum =
      (stripOverweight u rows cols (choicesFor policy (scramble ++ sampleRows p)) : ℚ) := by
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rw [List.map_congr_left (fun i _ => stageOverweight_eq i u policy scramble p rows cols hr hr0 hc0),
    ← List.sum_toFinset _ selectionStages_nodup, stripOverweight, Nat.cast_sum]
  apply Finset.sum_subset (subset_univ _)
  intro i _ hi
  rw [overweight_dense i (fun h => hi (List.mem_toFinset.mpr h)), Nat.cast_zero]

theorem events_overweight {m u W : ℕ} (D : Finset (Fin m)) (policy : RoutingPolicy)
    (scramble : List (Move m)) (p : Fin m → EvenWires) :
    ((events u W D).map fun e => e.overweight policy u scramble p).sum =
      (gridOverweight u W D (choicesFor policy (scramble ++ sampleRows p)) : ℚ) := by
  simp only [events, blocks, gridSelectionFor, List.flatMap_def, List.map_flatten, List.sum_flatten,
    List.map_map, Function.comp_def, gridOverweight, Nat.cast_list_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro pair hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  let S := stripRowsWithin D W k
  have h := stripOverweight_eq u policy scramble p _ _ (depthList_nodup S)
    (depthList_nonzero S) (depthList_nonzero (D \ S))
  simpa only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    Function.comp_def] using h

theorem chooseRows_overweight {m u W : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy)
    (hu : 0 < u) (D : Finset (Fin m)) (scramble : List (Move m))
    (alphabet : List EvenWires) (ha : ∀ a, a ∈ alphabet) :
    let p := Selection.chooseRows policy u scramble (events u W D) alphabet
    (gridOverweight u W D (choicesFor policy (scramble ++ sampleRows p)) : ℝ) ≤
      61 * (m : ℝ) ^ 2 * (72057594037927935 / 72057594037927936 : ℝ) ^ u := by
  dsimp only
  have h := Selection.chooseRows_pays rates u scramble (events u W D) (fun _ => events_valid D) alphabet ha
  dsimp only at h
  rw [events_overweight D] at h
  have hq := h.trans (mul_le_mul_of_nonneg_right (events_mass_le hu D)
    (pow_nonneg (by norm_num [Selection.decay]) _))
  have hr := (Rat.cast_le (K := ℝ)).mpr hq
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Selection.decay,
    Rat.cast_div] using hr

end Rubik.Cube.Slotnet61.Lookahead
