module

public import Rubik.Slotnet61Budget
public import Rubik.Slotnet61LookaheadEmit
import Mathlib.Tactic

/-! The expected grid length given uniform rare-branch bounds for the lookahead policy. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset Slotnet59 Network

set_option linter.concreteInstances false

variable [BlockBudget]

noncomputable def rareEvent {options : List (Bool → Equiv.Perm (Fin 24 → Color))}
    (policy : RoutingPolicy options) (i : Fin 61) (q : BalancedColoring) : Bool :=
  rareChoice i (bitAt policy q (refinedStageAt i))

def CertifiedRates {options : List (Bool → Equiv.Perm (Fin 24 → Color))}
    (policy : RoutingPolicy options) : Prop :=
  ∀ i : Fin 61, (parameters i).limit < (parameters i).width →
    ((univ.filter fun q : BalancedColoring => rareEvent policy i q).card : ℝ) ≤
      rate i * Fintype.card BalancedColoring

private theorem heavy_column_rate {m : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (i : Fin 61) (u : ℕ)
    (scramble : List (Move m)) (rows : List (Fin (m + 1))) (hr : rows.Nodup)
    (hr0 : 0 ∉ rows) (hlen : rows.length ≤ blockWidth i u) (col : Fin m) (hcol : col.succ ∉ rows) :
    ((univ.filter fun pick : Fin m → EvenWires => blockLimit i u <
      (OneTurnStage.columnSetting rows
        (fun c r => rareChoice i (choicesFor policy (scramble ++ sampleRows pick) (refinedStageAt i) c r))
        col.succ).card).card : ℝ) ≤
      (72057594037927935 / 72057594037927936 : ℝ) ^ u * Fintype.card (Fin m → EvenWires) := by
  classical
  by_cases hs : (parameters i).limit < (parameters i).width
  · exact heavy_event_column_rate_of (tilt := 16777217 / 16777216) (rareEvent policy i) (rate i) _ (rates i hs)
      scramble rows hr hr0 col hcol (by norm_num) (rarity_decay i u rows.length hlen)
  · let bad := univ.filter fun pick : Fin m → EvenWires => blockLimit i u <
      (OneTurnStage.columnSetting rows
        (fun c r => rareChoice i (choicesFor policy (scramble ++ sampleRows pick) (refinedStageAt i) c r))
        col.succ).card
    have hempty : bad = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro pick hp
      apply (not_lt_of_ge ?_) (mem_filter.mp hp).2
      exact (card_le_card (filter_subset _ _)).trans ((List.toFinset_card_le (l := rows)).trans
        (hlen.trans (Nat.mul_le_mul_right u (Nat.le_of_not_gt hs))))
    change (bad.card : ℝ) ≤ _
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

def overweightCost {m : ℕ} (i : Fin 61) (u : ℕ) (cols : List (Fin (m + 1)))
    (choices : Fin (m + 1) → Fin (m + 1) → Bool) (blocks : List (List (Fin (m + 1)))) : ℕ :=
  (blocks.map fun b => b.length * (heavies i u b cols choices).length).sum

private theorem mean_overweight {m : ℕ} (i : Fin 61) {u : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (hu : 0 < u)
    (scramble : List (Move m)) (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols) :
    mean (fun pick : Fin m → EvenWires => (overweightCost i u cols
      (choicesFor policy (scramble ++ sampleRows pick) (refinedStageAt i))
      (RowChunks.chunks (blockWidth i u) rows) : ℝ)) ≤
      rows.length * cols.length * (72057594037927935 / 72057594037927936 : ℝ) ^ u := by
  let blocks := RowChunks.chunks (blockWidth i u) rows
  let choices (a : Fin m → EvenWires) c r :=
    rareChoice i (choicesFor policy (scramble ++ sampleRows a) (refinedStageAt i) c r)
  let ρ : ℝ := (72057594037927935 / 72057594037927936) ^ u
  let bound (block : List (Fin (m + 1))) : ℝ := block.length * (cols.length * ρ)
  have hcol (block : List (Fin (m + 1))) (hb : block ∈ blocks) (col : Fin (m + 1)) (hc : col ∈ cols) :
      mean (fun a : Fin m → EvenWires =>
        if blockLimit i u < (OneTurnStage.columnSetting block (choices a) col).card
          then (1 : ℝ) else 0) ≤ ρ := by
    have hnonzero : col ≠ 0 := fun he => hc0 (he ▸ hc)
    let col' := col.pred hnonzero
    have he : col'.succ = col := Fin.succ_pred _ _
    obtain ⟨hsub, hwidth⟩ := RowChunks.mem_chunks _ _ _ hb
    have hout : col'.succ ∉ block := fun hm => hdis (hsub.subset (he ▸ hm)) hc
    have h := heavy_column_rate rates i u scramble block (hsub.nodup hr)
      (fun hm => hr0 (hsub.subset hm)) hwidth col' hout
    rw [he] at h
    unfold mean
    rw [sum_ite]
    simp only [sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    exact (div_le_iff₀ (by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin m → EvenWires)))).mpr h
  have hblock (b : List (Fin (m + 1))) (hb : b ∈ blocks) :
      mean (fun a : Fin m → EvenWires =>
        (b.length : ℝ) * (OneTurnStage.heavyColumns b cols (blockLimit i u) (choices a)).length) ≤
      bound b := by
    rw [mean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp_rw [length_heavyColumns]
    exact (mean_list_le cols _ _ (hcol b hb)).trans_eq (by simp)
  have h := mean_list_le blocks _ bound hblock
  have hrows : blocks.flatten = rows := RowChunks.chunks_flatten _ (width_positive i hu) _
  have hbound (bs : List (List (Fin (m + 1)))) :
      (bs.map bound).sum = bs.flatten.length * (cols.length * ρ) := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.flatten_cons, List.length_append, Nat.cast_add,
        bound, add_mul]
  rw [hbound, hrows] at h
  simpa only [overweightCost, heavies, Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul,
    ← mul_assoc] using h

private theorem mean_stage_length {m : ℕ} (i : Fin 61) {u : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (hu : 0 < u)
    (scramble : List (Move m)) (rows cols : List (Fin (m + 1))) (hr : rows.Nodup)
    (hr0 : 0 ∉ rows) (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols) (hcols : cols.length ≤ m) :
    mean (fun a : Fin m → EvenWires =>
      ((emitStage i u rows cols (choicesFor policy (scramble ++ sampleRows a) (refinedStageAt i))).length : ℝ)) ≤
      rows.length * ((m : ℝ) / blockWidth i u + 808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) +
        208 * m * (72057594037927935 / 72057594037927936 : ℝ) ^ u) + (4 * m + 404) := by
  let blocks := RowChunks.chunks (blockWidth i u) rows
  let choices (a : Fin m → EvenWires) := choicesFor policy (scramble ++ sampleRows a) (refinedStageAt i)
  let rho : ℝ := (72057594037927935 / 72057594037927936 : ℝ) ^ u
  have hmean := mean_overweight i rates hu scramble rows cols hr hr0 hc0 hdis
  have hlen : blocks.length = rows.length / blockWidth i u + 1 := RowChunks.chunks_length _ _
  have hpadding := OneTurnStage.padding_lt blocks.length
  have hp : 0 < (blockWidth i u : ℝ) := by exact_mod_cast width_positive i hu
  have hd : ((rows.length / blockWidth i u : ℕ) : ℝ) ≤ (rows.length : ℝ) / blockWidth i u :=
    (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self rows.length (blockWidth i u))
  have hcount : ((blocks.length + OneTurnStage.padding blocks.length : ℕ) : ℝ) ≤
      (rows.length : ℝ) / blockWidth i u + 4 := by
    rw [hlen] at hpadding ⊢
    have hpad : OneTurnStage.padding (rows.length / blockWidth i u + 1) ≤ 3 := by omega
    have hpad' : (OneTurnStage.padding (rows.length / blockWidth i u + 1) : ℝ) ≤ 3 := by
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
          208 * (rows.length * (2 : ℝ) ^ (BlockBudget.bits * u) + overweightCost i u cols (choices a) blocks)) := by
      apply mean_mono
      intro a
      simpa only [overweightCost, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
        (Nat.cast_le.mpr (emitStage_length i hu rows cols hr (choices a)) :
          ((emitStage i u rows cols (choices a)).length : ℝ) ≤ _)
    _ ≤ ((rows.length : ℝ) / blockWidth i u + 4) * m +
        404 * (rows.length + (rows.length + 1)) +
        208 * (rows.length * (2 : ℝ) ^ (BlockBudget.bits * u) + rows.length * m * rho) := by
      rw [mean_add, mean_const, mean_mul, mean_add, mean_const]
      push_cast at hcount
      gcongr
    _ = _ := by dsimp [rho]; ring

private theorem column_rate_sum (m : ℝ) {u : ℕ} (hu : 0 < u) :
    (∑ i : Fin 61, m / (blockWidth i u : ℝ)) = (widthScore : ℝ) * (m / (BlockBudget.bits * u)) := by
  rw [← stage_width_cost_real, sum_mul]
  apply sum_congr rfl
  intro i _
  have he : blockWidth i u = blockWidth i 1 * u := by simp [blockWidth]
  have hp : (blockWidth i 1 : ℝ) ≠ 0 := by
    exact_mod_cast (width_positive i Nat.one_pos).ne'
  have hp' : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hb : (BlockBudget.bits : ℝ) ≠ 0 := by exact_mod_cast BlockBudget.bits_pos.ne'
  rw [he, Nat.cast_mul]
  field_simp

private theorem mean_strip_length {m : ℕ} {u : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (hu : 0 < u) (scramble : List (Move m))
    (rows cols : List (Fin (m + 1))) (hr : rows.Nodup) (hr0 : 0 ∉ rows)
    (hc0 : 0 ∉ cols) (hdis : List.Disjoint rows cols) (hcols : cols.length ≤ m) :
    mean (fun a : Fin m → EvenWires =>
      ((emitStrip u rows cols (choicesFor policy (scramble ++ sampleRows a))).length : ℝ)) ≤
      rows.length * ((widthScore : ℝ) * ((m : ℝ) / (BlockBudget.bits * u)) +
        61 * (808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) + 208 * m * (72057594037927935 / 72057594037927936 : ℝ) ^ u)) +
        61 * (4 * m + 404) := by
  let bound (i : Fin 61) : ℝ :=
    rows.length * ((m : ℝ) / blockWidth i u + 808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) +
      208 * m * (72057594037927935 / 72057594037927936 : ℝ) ^ u) + (4 * m + 404)
  have hs := mean_list_le refinedStages
    (fun (a : Fin m → EvenWires) t => ((emitStage (refinedStageNumber t) u rows cols
      (choicesFor policy (scramble ++ sampleRows a) t)).length : ℝ))
    (fun t => bound (refinedStageNumber t)) (fun t ht => by
      simpa only [refinedStageAt_refinedStageNumber t ht] using
        mean_stage_length (refinedStageNumber t) rates hu scramble rows cols hr hr0 hc0 hdis hcols)
  calc
    _ ≤ (refinedStages.map fun t => bound (refinedStageNumber t)).sum := by
      simpa only [emitStrip, List.length_flatMap, Nat.cast_list_sum, List.map_map,
        Function.comp_def] using hs
    _ = _ := by
      change (refinedStages.map (bound ∘ refinedStageNumber)).sum = _
      rw [← List.map_map, map_refinedStageNumber, ← List.sum_toFinset _ (List.nodup_finRange _),
        List.toFinset_finRange]
      simp only [bound, ← add_assoc, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [column_rate_sum _ hu]
      ring

/-- The expected cost bound for the grid plus the preliminary row words. -/
noncomputable def gridBudget (m u W : ℕ) : ℝ :=
  m * ((widthScore : ℝ) * ((m : ℝ) / (BlockBudget.bits * u)) +
    61 * (808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) + 208 * m * (72057594037927935 / 72057594037927936 : ℝ) ^ u)) +
    ((m : ℝ) / W + 1) * (61 * (4 * m + 404)) + m * sampleWordBound

theorem exists_grid_budget {m : ℕ} {u W : ℕ} {policy : RoutingPolicy} (rates : CertifiedRates policy) (hu : 0 < u) (hW : 0 < W)
    (D : Finset (Fin m)) (scramble : List (Move m)) :
    ∃ a : Fin m → EvenWires,
      ((sampleRows a).length : ℝ) +
        (emitGrid u W D (choicesFor policy (scramble ++ sampleRows a))).length ≤ gridBudget m u W := by
  let coefficient : ℝ := (widthScore : ℝ) * ((m : ℝ) / (BlockBudget.bits * u)) +
    61 * (808 + 208 * (2 : ℝ) ^ (BlockBudget.bits * u) + 208 * m * (72057594037927935 / 72057594037927936 : ℝ) ^ u)
  let fixed : ℝ := 61 * (4 * m + 404)
  let strips := partitionStrips D W
  let cost (a : Fin m → EvenWires) : ℝ :=
    (emitGrid u W D (choicesFor policy (scramble ++ sampleRows a))).length
  have hs := mean_list_le strips
    (fun (a : Fin m → EvenWires) pair => ((emitStrip u pair.1 pair.2
      (choicesFor policy (scramble ++ sampleRows a))).length : ℝ))
    (fun pair => pair.1.length * coefficient + fixed) (fun pair hp => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
      let S := stripRowsWithin D W k
      exact mean_strip_length rates hu scramble _ _ (depthList_nodup S) (depthList_nonzero S)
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
      simpa only [cost, emitGrid, List.length_flatMap, Nat.cast_list_sum,
        List.map_map, Function.comp_def, strips] using hs
    have hD : (D.card : ℝ) ≤ m := by
      exact_mod_cast (show D.card ≤ m by simpa only [Fintype.card_fin] using card_le_univ D)
    have hscore := widthScore_nonneg
    exact hmain.trans (by dsimp [coefficient, fixed]; gcongr)
  obtain ⟨a, ha⟩ := exists_le_mean cost
  refine ⟨a, ?_⟩
  have hsamp : ((sampleRows a).length : ℝ) ≤ m * sampleWordBound := by
    exact_mod_cast sampleRows_length_le a
  have htotal := add_le_add hsamp (ha.trans hc)
  change (sampleRows a).length + cost a ≤ _
  exact htotal.trans_eq (by unfold gridBudget coefficient fixed; ring)

end Rubik.Cube.Slotnet61.Lookahead
