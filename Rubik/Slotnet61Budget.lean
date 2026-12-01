module

public import Rubik.Slotnet61HeavyColumns
import Mathlib.Tactic

/-! Sum the column, row-walk, and overweight costs of the compiled grid. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Finset Slotnet59

private noncomputable def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

private theorem mean_mono {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

private theorem mean_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

private theorem mean_mul {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    mean (fun a => c * f a) = c * mean f := by
  rw [mean, ← mul_sum, mul_div_assoc, mean]

private theorem mean_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    mean (fun _ : A => c) = c := by
  have hp : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem mean_list_le {A T : Type*} [Fintype A] (xs : List T)
    (cost : A → T → ℝ) (bound : T → ℝ) (h : ∀ t ∈ xs, mean (fun a => cost a t) ≤ bound t) :
    mean (fun a => (xs.map (cost a)).sum) ≤ (xs.map bound).sum := by
  induction xs with
  | nil => simp [mean]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mean_add]
    exact add_le_add (h t List.mem_cons_self) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

private theorem exists_le_mean {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    ∃ a, f a ≤ mean f := by
  by_contra! h
  have hp : 0 < (Fintype.card A : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A)
  have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun a _ => h a)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hh
  have he : (Fintype.card A : ℝ) * mean f = ∑ a, f a := by
    unfold mean
    field_simp
  rw [he] at hh
  exact (lt_irrefl _) hh

private theorem length_heavyColumns {m : ℕ} (rows cols : List (Fin (m + 1))) (k : ℕ)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    ((OneTurnStage.heavyColumns rows cols k choice).length : ℝ) =
      (cols.map fun col => if k < (OneTurnStage.columnSetting rows choice col).card
        then (1 : ℝ) else 0).sum := by
  induction cols with
  | nil => simp [OneTurnStage.heavyColumns]
  | cons col cols ih =>
    simp only [OneTurnStage.heavyColumns, List.filter_cons, decide_eq_true_eq,
      List.map_cons, List.sum_cons] at ih ⊢
    split <;> simp [ih, add_comm]

private theorem mean_overweight {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (scramble : List (Move m)) (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols) :
    mean (fun pick : Fin m → EvenWires => (overweightCost i u cols
      (choicesFor (scramble ++ sampleRows pick) (stageAt i))
      (RowChunks.chunks (substripWidth i u) rows) : ℝ)) ≤
      rows.length * cols.length * (4095 / 4096 : ℝ) ^ u := by
  let blocks := RowChunks.chunks (substripWidth i u) rows
  let choices (a : Fin m → EvenWires) := choicesFor (scramble ++ sampleRows a) (stageAt i)
  let ρ : ℝ := (4095 / 4096) ^ u
  let bound (block : List (Fin (m + 1))) : ℝ := block.length * (cols.length * ρ)
  have hcol (block : List (Fin (m + 1))) (hb : block ∈ blocks) (col : Fin (m + 1)) (hc : col ∈ cols) :
      mean (fun a : Fin m → EvenWires =>
        if substripLimit i u < (OneTurnStage.columnSetting block (choices a) col).card
          then (1 : ℝ) else 0) ≤ ρ := by
    have hnonzero : col ≠ 0 := fun he => hc0 (he ▸ hc)
    let col' := col.pred hnonzero
    have he : col'.succ = col := Fin.succ_pred _ _
    obtain ⟨hsub, hwidth⟩ := RowChunks.mem_chunks _ _ _ hb
    have hout : col'.succ ∉ block := fun hm => hdis (hsub.subset (he ▸ hm)) hc
    have h := heavy_column_rate i u scramble block (hsub.nodup hr)
      (fun hm => hr0 (hsub.subset hm)) hwidth col' hout
    rw [he] at h
    unfold mean
    rw [sum_ite]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    exact (div_le_iff₀ (by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin m → EvenWires)))).mpr h
  have hblock (b : List (Fin (m + 1))) (hb : b ∈ blocks) :
      mean (fun a : Fin m → EvenWires =>
        (b.length : ℝ) * (OneTurnStage.heavyColumns b cols (substripLimit i u) (choices a)).length) ≤
      bound b := by
    rw [mean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp_rw [length_heavyColumns]
    exact (mean_list_le cols _ _ (hcol b hb)).trans_eq (by simp)
  have h := mean_list_le blocks _ bound hblock
  have hrows : blocks.flatten = rows := RowChunks.chunks_flatten _ (substripWidth_pos i hu) _
  have hbound (bs : List (List (Fin (m + 1)))) :
      (bs.map bound).sum = bs.flatten.length * (cols.length * ρ) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.length_append, Nat.cast_add,
        bound, add_mul]
  rw [hbound, hrows] at h
  simpa only [overweightCost, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul,
    ← mul_assoc] using h

private theorem mean_stage_length {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (scramble : List (Move m)) (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols) (hcols : cols.length ≤ m) :
    mean (fun a : Fin m → EvenWires =>
      ((compileStage i u rows cols (choicesFor (scramble ++ sampleRows a) (stageAt i))).length : ℝ)) ≤
      rows.length * ((m : ℝ) / substripWidth i u + 808 + 208 * (2 : ℝ) ^ (176 * u) +
        208 * m * (4095 / 4096 : ℝ) ^ u) + (4 * m + 404) := by
  let blocks := RowChunks.chunks (substripWidth i u) rows
  let choices (a : Fin m → EvenWires) := choicesFor (scramble ++ sampleRows a) (stageAt i)
  let rho : ℝ := (4095 / 4096 : ℝ) ^ u
  have hmean := mean_overweight i hu scramble rows cols hr hr0 hc0 hdis
  have hlen : blocks.length = rows.length / substripWidth i u + 1 := RowChunks.chunks_length _ _
  have hpadding := OneTurnStage.padding_lt blocks.length
  have hp : 0 < (substripWidth i u : ℝ) := by exact_mod_cast substripWidth_pos i hu
  have hd : ((rows.length / substripWidth i u : ℕ) : ℝ) ≤ (rows.length : ℝ) / substripWidth i u :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self rows.length (substripWidth i u))
  have hcount : ((blocks.length + OneTurnStage.padding blocks.length : ℕ) : ℝ) ≤
      (rows.length : ℝ) / substripWidth i u + 4 := by
    rw [hlen] at hpadding ⊢
    have hpad : OneTurnStage.padding (rows.length / substripWidth i u + 1) ≤ 3 := by omega
    have hpad' : (OneTurnStage.padding (rows.length / substripWidth i u + 1) : ℝ) ≤ 3 := by
      exact_mod_cast hpad
    push_cast
    linarith
  have hblocks : blocks.length ≤ rows.length + 1 := by
    rw [hlen]
    exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have hc : (cols.length : ℝ) ≤ m := by exact_mod_cast hcols
  have hb : (blocks.length : ℝ) ≤ rows.length + 1 := by exact_mod_cast hblocks
  have hw : mean (fun a : Fin m → EvenWires =>
      (overweightCost i u cols (choices a) blocks : ℝ)) ≤ rows.length * m * rho :=
    hmean.trans (by gcongr)
  calc
    _ ≤ mean (fun a : Fin m → EvenWires =>
        (blocks.length + (OneTurnStage.padding blocks.length : ℝ)) * cols.length +
          404 * (rows.length + (blocks.length : ℝ)) +
          208 * (rows.length * (2 : ℝ) ^ (176 * u) + overweightCost i u cols (choices a) blocks)) := by
      apply mean_mono
      intro a
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        (Nat.cast_le.mpr (compileStage_length_le i hu rows cols hr (choices a)) :
          ((compileStage i u rows cols (choices a)).length : ℝ) ≤ _)
    _ ≤ ((rows.length : ℝ) / substripWidth i u + 4) * m +
        404 * (rows.length + (rows.length + 1)) +
        208 * (rows.length * (2 : ℝ) ^ (176 * u) + rows.length * m * rho) := by
      rw [mean_add, mean_const, mean_mul, mean_add, mean_const]
      push_cast at hcount
      gcongr
    _ = _ := by dsimp [rho]; ring

private theorem map_stageNumber : physicalStages.map stageNumber = List.finRange 61 := by
  apply List.ext_getElem
  · simp [physicalStages_length]
  · intro i hl hr
    have hi : i < 61 := by simpa using hr
    rw [List.getElem_map, List.getElem_finRange]
    exact stageNumber_stageAt (⟨i, hi⟩ : Fin 61)

private theorem column_rate_sum (m : ℝ) {u : ℕ} (hu : 0 < u) :
    (∑ i : Fin 61, m / (substripWidth i u : ℝ)) = (36131571691517771927 / 648542237287089600) * (m / (176 * u)) := by
  have hc : (∑ i : Fin 61, 176 / (substripWidth i 1 : ℝ)) = 36131571691517771927 / 648542237287089600 := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) stage_width_cost
    push_cast at h
    exact h
  rw [← hc, sum_mul]
  apply sum_congr rfl
  intro i _
  have he := substripWidth_scale i u
  have hp : (substripWidth i 1 : ℝ) ≠ 0 := by
    exact_mod_cast (substripWidth_pos i Nat.one_pos).ne'
  have hp' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [he, Nat.cast_mul]
  field_simp

private theorem mean_strip_length {m : ℕ} {u : ℕ} (hu : 0 < u) (scramble : List (Move m))
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows)
    (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols) (hcols : cols.length ≤ m) :
    mean (fun a : Fin m → EvenWires =>
      ((compileStrip u rows cols (choicesFor (scramble ++ sampleRows a))).length : ℝ)) ≤
      rows.length * ((36131571691517771927 / 648542237287089600) * ((m : ℝ) / (176 * u)) +
        61 * (808 + 208 * (2 : ℝ) ^ (176 * u) + 208 * m * (4095 / 4096 : ℝ) ^ u)) +
        61 * (4 * m + 404) := by
  let bound (i : Fin 61) : ℝ :=
    rows.length * ((m : ℝ) / substripWidth i u + 808 + 208 * (2 : ℝ) ^ (176 * u) +
      208 * m * (4095 / 4096 : ℝ) ^ u) + (4 * m + 404)
  have hs := mean_list_le physicalStages
    (fun (a : Fin m → EvenWires) t => ((compileStage (stageNumber t) u rows cols
      (choicesFor (scramble ++ sampleRows a) t)).length : ℝ))
    (fun t => bound (stageNumber t)) (fun t ht => by
      simpa only [stageAt_stageNumber t ht] using
        mean_stage_length (stageNumber t) hu scramble rows cols hr hr0 hc0 hdis hcols)
  calc
    _ ≤ (physicalStages.map fun t => bound (stageNumber t)).sum := by
      simpa only [compileStrip, List.length_flatMap, Nat.cast_list_sum, List.map_map,
        Function.comp_def] using hs
    _ = _ := by
      change (physicalStages.map (bound ∘ stageNumber)).sum = _
      rw [← List.map_map, map_stageNumber, ← List.sum_toFinset _ (List.nodup_finRange _),
        List.toFinset_finRange]
      simp only [bound, ← add_assoc, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [column_rate_sum _ hu]
      ring

theorem partition_row_count {m W : ℕ} (D : Finset (Fin m)) :
    ((partitionStrips D W).map fun pair => pair.1.length).sum = D.card := by
  simp only [partitionStrips, List.map_map, Function.comp_def, depthList, List.length_map, length_sort]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have he (k : ℕ) : stripRowsWithin D W k = D.filter (fun i => i.val / W = k) := by
    ext i
    simp [stripRowsWithin, RectangleStage.stripRows, and_comm]
  simp_rw [he]
  exact (card_eq_sum_card_fiberwise (f := fun i : Fin m => i.val / W)
    (t := range (m / W + 1)) (s := D) (fun i _ =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)))).symm

private theorem list_sum_affine {A : Type*} (xs : List A) (n : A → ℕ) (a b : ℝ) :
    (xs.map fun x => (n x : ℝ) * a + b).sum = (xs.map n).sum * a + xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- The expected cost bound for the grid plus the preliminary row words. -/
noncomputable def gridBudget (m u W : ℕ) : ℝ :=
  m * ((36131571691517771927 / 648542237287089600) * ((m : ℝ) / (176 * u)) +
    61 * (808 + 208 * (2 : ℝ) ^ (176 * u) + 208 * m * (4095 / 4096 : ℝ) ^ u)) +
    ((m : ℝ) / W + 1) * (61 * (4 * m + 404)) + m * sampleWordBound

theorem exists_grid_budget {m : ℕ} {u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (scramble : List (Move m)) :
    ∃ a : Fin m → EvenWires,
      ((sampleRows a).length : ℝ) +
        (compileGrid u W D (choicesFor (scramble ++ sampleRows a))).length ≤ gridBudget m u W := by
  let coefficient : ℝ := (36131571691517771927 / 648542237287089600) * ((m : ℝ) / (176 * u)) +
    61 * (808 + 208 * (2 : ℝ) ^ (176 * u) + 208 * m * (4095 / 4096 : ℝ) ^ u)
  let fixed : ℝ := 61 * (4 * m + 404)
  let strips := partitionStrips D W
  let cost (a : Fin m → EvenWires) : ℝ :=
    (compileGrid u W D (choicesFor (scramble ++ sampleRows a))).length
  have hs := mean_list_le strips
    (fun (a : Fin m → EvenWires) pair => ((compileStrip u pair.1 pair.2
      (choicesFor (scramble ++ sampleRows a))).length : ℝ))
    (fun pair => pair.1.length * coefficient + fixed) (fun pair hp => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      let S := stripRowsWithin D W k
      exact mean_strip_length hu scramble _ _ (depthList_nodup S) (depthList_nonzero S)
        (depthList_nonzero (D \ S)) (OneTurnSchedule.disjoint_depths S (D \ S) disjoint_sdiff)
        (by simpa only [depthList, List.length_map, length_sort, Fintype.card_fin] using
          card_le_univ (D \ S)))
  have hsize : (strips.length : ℝ) ≤ (m : ℝ) / W + 1 := by
    simp only [strips, partitionStrips, List.length_map, List.length_range, Nat.cast_add, Nat.cast_one]
    apply (add_le_add_iff_right 1).mpr
    apply (le_div_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self m W
  have hc : mean cost ≤ m * coefficient + ((m : ℝ) / W + 1) * fixed := by
    rw [list_sum_affine, show (strips.map fun t => t.1.length).sum = D.card from partition_row_count D] at hs
    have hmain : mean cost ≤ D.card * coefficient + strips.length * fixed := by
      simpa only [cost, compileGrid, List.length_flatMap, Nat.cast_list_sum,
        List.map_map, Function.comp_def, strips] using hs
    have hD : (D.card : ℝ) ≤ m := by
      exact_mod_cast (show D.card ≤ m by simpa only [Fintype.card_fin] using card_le_univ D)
    exact hmain.trans (by dsimp [coefficient, fixed]; gcongr)
  obtain ⟨a, ha⟩ := exists_le_mean cost
  refine ⟨a, ?_⟩
  have hsamp : ((sampleRows a).length : ℝ) ≤ m * sampleWordBound := by
    exact_mod_cast sampleRows_length_le a
  have htotal := add_le_add hsamp (ha.trans hc)
  change (sampleRows a).length + cost a ≤ _
  exact htotal.trans_eq (by unfold gridBudget coefficient fixed; ring)

/-- The only assignment-dependent part of the bound for one strip. -/
def stripOverweight {m : ℕ} (u : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : ℕ :=
  ∑ i : Fin 61, overweightCost i u cols (choice (stageAt i))
    (RowChunks.chunks (substripWidth i u) rows)

def gridOverweight {m : ℕ} (u W : ℕ) (D : Finset (Fin m))
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) : ℕ :=
  ((partitionStrips D W).map fun (rows, cols) => stripOverweight u rows cols choice).sum

private theorem sum_map_le_of_mem {A : Type*} (xs : List A) (f g : A → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

def stageMoveBound {m : ℕ} (i : Fin 61) (u : ℕ) (rows cols : List (Fin (m + 1)))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) : ℕ :=
  let bs := RowChunks.chunks (substripWidth i u) rows
  (bs.length + OneTurnStage.padding bs.length) * cols.length + 404 * (rows.length + bs.length) +
    208 * (rows.length * 2 ^ (176 * u) + overweightCost i u cols choice bs)

theorem stage_fixed_length_of {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hc : cols.length ≤ m)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (len extra : ℕ)
    (hbound : len ≤ stageMoveBound i u rows cols choice + extra *
      (RowChunks.chunks (substripWidth i u) rows).length) :
    (len : ℝ) ≤
      rows.length * ((m : ℝ) / substripWidth i u + 808 + 208 * (2 : ℝ) ^ (176 * u) + extra) +
      (4 * m + 404 + extra) + 208 * overweightCost i u cols choice (RowChunks.chunks (substripWidth i u) rows) := by
  let bs := RowChunks.chunks (substripWidth i u) rows
  have he : bs.length = rows.length / substripWidth i u + 1 := RowChunks.chunks_length _ _
  have hp : 0 < (substripWidth i u : ℝ) := by exact_mod_cast substripWidth_pos i hu
  have hd : ((rows.length / substripWidth i u : ℕ) : ℝ) ≤ (rows.length : ℝ) / substripWidth i u :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self rows.length (substripWidth i u))
  have hpad : (OneTurnStage.padding bs.length : ℝ) ≤ 3 := by
    exact_mod_cast (show OneTurnStage.padding bs.length ≤ 3 from
      Nat.le_of_lt_succ (OneTurnStage.padding_lt _))
  have hcount : (bs.length : ℝ) + OneTurnStage.padding bs.length ≤
      (rows.length : ℝ) / substripWidth i u + 4 := by
    nth_rw 1 [he]
    push_cast
    linarith
  have hblocks : (bs.length : ℝ) ≤ rows.length + 1 := by
    rw [he]
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_self rows.length (substripWidth i u)) 1
  have hcols : (cols.length : ℝ) ≤ m := by exact_mod_cast hc
  calc
    _ ≤ ((bs.length : ℝ) + OneTurnStage.padding bs.length) * cols.length +
        404 * (rows.length + (bs.length : ℝ)) +
        208 * (rows.length * (2 : ℝ) ^ (176 * u) + overweightCost i u cols choice bs) + extra * bs.length := by
      simpa only [stageMoveBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        (Nat.cast_le.mpr hbound : (_ : ℝ) ≤ _)
    _ ≤ ((rows.length : ℝ) / substripWidth i u + 4) * m +
        404 * (rows.length + (rows.length + 1)) +
        208 * (rows.length * (2 : ℝ) ^ (176 * u) + overweightCost i u cols choice bs) + extra * (rows.length + 1) := by gcongr
    _ = _ := by ring

private theorem compileStage_fixed_length {m : ℕ} (i : Fin 61) {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.length ≤ m)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) :
    ((compileStage i u rows cols choice).length : ℝ) ≤
      rows.length * ((m : ℝ) / substripWidth i u + 808 + 208 * (2 : ℝ) ^ (176 * u)) +
      (4 * m + 404) + 208 * overweightCost i u cols choice
        (RowChunks.chunks (substripWidth i u) rows) := by
  simpa only [Nat.cast_zero, add_zero] using stage_fixed_length_of i hu rows cols hc choice _ 0
    (by simpa only [Nat.zero_mul, Nat.add_zero, stageMoveBound] using compileStage_length_le i hu rows cols hr choice)

private theorem compileStrip_fixed_length {m : ℕ} {u : ℕ} (hu : 0 < u)
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hc : cols.length ≤ m)
    (choice : OneTurnStage → Fin (m + 1) → Fin (m + 1) → Bool) :
    ((compileStrip u rows cols choice).length : ℝ) ≤
      rows.length * ((36131571691517771927 / 648542237287089600) * ((m : ℝ) / (176 * u)) +
        61 * (808 + 208 * (2 : ℝ) ^ (176 * u))) +
      61 * (4 * m + 404) + 208 * stripOverweight u rows cols choice := by
  let bound (i : Fin 61) : ℝ :=
    rows.length * ((m : ℝ) / substripWidth i u + 808 + 208 * (2 : ℝ) ^ (176 * u)) +
      (4 * m + 404) + 208 * overweightCost i u cols (choice (stageAt i))
        (RowChunks.chunks (substripWidth i u) rows)
  have hs := sum_map_le_of_mem physicalStages
    (fun t => ((compileStage (stageNumber t) u rows cols (choice t)).length : ℝ))
    (bound ∘ stageNumber) (fun t ht => by
      simpa only [Function.comp_apply, bound, stageAt_stageNumber t ht] using
        compileStage_fixed_length (stageNumber t) hu rows cols hr hc (choice t))
  calc
    _ ≤ (physicalStages.map (bound ∘ stageNumber)).sum := by
      simpa only [compileStrip, List.length_flatMap, Nat.cast_list_sum, List.map_map,
        Function.comp_def] using hs
    _ = _ := by
      rw [← List.map_map, map_stageNumber, ← List.sum_toFinset _ (List.nodup_finRange _),
        List.toFinset_finRange]
      simp only [bound, ← add_assoc, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, stripOverweight, Nat.cast_sum]
      rw [column_rate_sum _ hu]
      ring

/-- A choice with bounded total overweight cost is sufficient for the
original grid move bound. The individual blocks may exceed their budgets. -/
theorem grid_length_of_overweight {m u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (p : Fin m → EvenWires) (scramble : List (Move m))
    (hOver : (gridOverweight u W D (choicesFor (scramble ++ sampleRows p)) : ℝ) ≤
      61 * m ^ 2 * (4095 / 4096 : ℝ) ^ u) :
    ((sampleRows p).length : ℝ) +
      (compileGrid u W D (choicesFor (scramble ++ sampleRows p))).length ≤ gridBudget m u W := by
  let f := choicesFor (scramble ++ sampleRows p)
  let strips := partitionStrips D W
  let c : ℝ := (36131571691517771927 / 648542237287089600) * ((m : ℝ) / (176 * u)) + 61 * (808 + 208 * (2 : ℝ) ^ (176 * u))
  let d : ℝ := 61 * (4 * m + 404)
  have hs := sum_map_le_of_mem strips (fun b => ((compileStrip u b.1 b.2 f).length : ℝ))
    (fun b => b.1.length * c + d + 208 * stripOverweight u b.1 b.2 f) (fun b hb => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      let S := stripRowsWithin D W k
      exact compileStrip_fixed_length hu _ _ (depthList_nodup S)
        (by simpa only [depthList, List.length_map, length_sort, Fintype.card_fin] using
          card_le_univ (D \ S)) f)
  have hlen : (strips.length : ℝ) ≤ (m : ℝ) / W + 1 := by
    simp only [strips, partitionStrips, List.length_map, List.length_range, Nat.cast_add, Nat.cast_one]
    apply (add_le_add_iff_right 1).mpr
    apply (le_div_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr
    exact_mod_cast Nat.div_mul_le_self m W
  have hD : (D.card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ D |>.trans_eq (Fintype.card_fin m))
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum : (strips.map fun b => b.1.length * c + d + 208 * stripOverweight u b.1 b.2 f).sum =
      D.card * c + strips.length * d + 208 * gridOverweight u W D f := by
    rw [List.sum_map_add, list_sum_affine, show (strips.map fun b => b.1.length).sum = D.card from
      partition_row_count D, List.sum_map_mul_left, gridOverweight, Nat.cast_list_sum]
    simp only [List.map_map, Function.comp_def, strips]
  have hlo : ((compileGrid u W D f).length : ℝ) ≤
      D.card * c + strips.length * d + 208 * gridOverweight u W D f := by
    rw [← hsum]
    simpa only [compileGrid, List.length_flatMap, Nat.cast_list_sum,
      List.map_map, Function.comp_def, strips] using hs
  have hsample : ((sampleRows p).length : ℝ) ≤ m * sampleWordBound := by
    exact_mod_cast sampleRows_length_le p
  have hgrid : ((compileGrid u W D f).length : ℝ) ≤
      m * c + ((m : ℝ) / W + 1) * d + 208 * (61 * m ^ 2 * (4095 / 4096 : ℝ) ^ u) :=
    hlo.trans (by gcongr)
  exact (add_le_add hsample hgrid).trans_eq (by simp only [gridBudget, c, d]; ring)

/-- A stage implementation with a fixed additional cost per block keeps the
same leading grid coefficient. -/
theorem grid_length_of_stage_lengths {m u W : ℕ} (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (p : Fin m → EvenWires) (scramble : List (Move m))
    (size : ℕ → Fin 61 → ℕ) (extra : ℕ)
    (hsize : ∀ k < m / W + 1, ∀ i : Fin 61,
      let S := stripRowsWithin D W k
      let rs := depthList S
      let cs := depthList (D \ S)
      let f := choicesFor (scramble ++ sampleRows p) (stageAt i)
      size k i ≤ stageMoveBound i u rs cs f + extra * (RowChunks.chunks (substripWidth i u) rs).length)
    (hOver : (gridOverweight u W D (choicesFor (scramble ++ sampleRows p)) : ℝ) ≤
      61 * m ^ 2 * (4095 / 4096 : ℝ) ^ u) :
    ((sampleRows p).length : ℝ) +
      ((((List.range (m / W + 1)).map fun k => ((List.finRange 61).map (size k)).sum).sum : ℕ) : ℝ) ≤
        gridBudget m u W + 122 * extra * (m + 1) := by
  let ks := List.range (m / W + 1)
  let rs (k : ℕ) := depthList (stripRowsWithin D W k)
  let cs (k : ℕ) := depthList (D \ stripRowsWithin D W k)
  let f := choicesFor (scramble ++ sampleRows p)
  let c : ℝ := (36131571691517771927 / 648542237287089600) * ((m : ℝ) / (176 * u)) + 61 * (808 + 208 * (2 : ℝ) ^ (176 * u))
  let d : ℝ := 61 * (4 * m + 404)
  let delta : ℝ := 61 * extra
  have hk (k : ℕ) (hm : k ∈ ks) : ((((List.finRange 61).map (size k)).sum : ℕ) : ℝ) ≤
      (rs k).length * (c + delta) + (d + delta) + 208 * stripOverweight u (rs k) (cs k) f := by
    have hc : (cs k).length ≤ m := by
      simp only [cs, depthList, List.length_map, length_sort]
      exact (card_le_univ _).trans_eq (Fintype.card_fin m)
    simp only [Nat.cast_list_sum, List.map_map, Function.comp_def]
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    calc
      _ ≤ ∑ i : Fin 61, ((rs k).length * ((m : ℝ) / substripWidth i u + 808 + 208 * (2 : ℝ) ^ (176 * u) + extra) +
          (4 * m + 404 + extra) + 208 * overweightCost i u (cs k) (f (stageAt i))
            (RowChunks.chunks (substripWidth i u) (rs k))) :=
        sum_le_sum (fun i _ => stage_fixed_length_of i hu (rs k) (cs k) hc _ _ extra (hsize k (List.mem_range.mp hm) i))
      _ = _ := by
        simp only [← add_assoc, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat, stripOverweight, Nat.cast_sum]
        rw [column_rate_sum _ hu]
        unfold c d delta
        ring
  have hrow : (ks.map fun k => (rs k).length).sum = D.card := by
    simpa only [partitionStrips, List.map_map, Function.comp_def, ks, rs] using partition_row_count (W := W) D
  have hcol : (ks.length : ℝ) ≤ (m : ℝ) / W + 1 := by
    simp only [ks, List.length_range, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact (le_div_iff₀ (by exact_mod_cast hW : 0 < (W : ℝ))).mpr (by exact_mod_cast Nat.div_mul_le_self m W)
  have hks : (ks.length : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (show ks.length ≤ m + 1 by rw [List.length_range]; exact Nat.add_le_add_right (Nat.div_le_self ..) 1)
  have hD : (D.card : ℝ) ≤ m := by exact_mod_cast (card_le_univ D |>.trans_eq (Fintype.card_fin m))
  have hdelta : 0 ≤ delta := by unfold delta; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hs := sum_map_le_of_mem ks (fun k => ((((List.finRange 61).map (size k)).sum : ℕ) : ℝ))
    (fun k => (rs k).length * (c + delta) + (d + delta) + 208 * stripOverweight u (rs k) (cs k) f) hk
  have hs' : (ks.map fun k => (rs k).length * (c + delta) + (d + delta) + 208 * stripOverweight u (rs k) (cs k) f).sum =
      D.card * c + ks.length * d + 208 * gridOverweight u W D f + (D.card + ks.length) * delta := by
    rw [List.sum_map_add, list_sum_affine, hrow, List.sum_map_mul_left, gridOverweight, Nat.cast_list_sum]
    simp only [partitionStrips, ks, rs, cs, List.map_map, Function.comp_def]
    ring
  rw [hs'] at hs
  have hsample : ((sampleRows p).length : ℝ) ≤ m * sampleWordBound := by exact_mod_cast sampleRows_length_le p
  have hmain : (ks.map fun k => ((((List.finRange 61).map (size k)).sum : ℕ) : ℝ)).sum ≤
      m * c + ((m : ℝ) / W + 1) * d + 208 * (61 * m ^ 2 * (4095 / 4096 : ℝ) ^ u) + ((m : ℝ) + (m + 1)) * delta :=
    hs.trans (by gcongr)
  rw [Nat.cast_list_sum, List.map_map]
  refine (add_le_add hsample hmain).trans ?_
  have hslack : ((m : ℝ) + (m + 1)) * delta ≤ 2 * (m + 1) * delta :=
    mul_le_mul_of_nonneg_right (by linarith) hdelta
  calc
    _ ≤ m * sampleWordBound +
        (m * c + ((m : ℝ) / W + 1) * d + 208 * (61 * m ^ 2 * (4095 / 4096 : ℝ) ^ u) +
          2 * (m + 1) * delta) := by gcongr
    _ = _ := by unfold gridBudget c d delta; ring

end Rubik.Cube.Slotnet61
