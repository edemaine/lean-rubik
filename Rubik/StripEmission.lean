module

public import Rubik.Permnet61StripRAM
public import Rubik.WholeCube
import Mathlib.Tactic

/-! Turn the sorted column records into corrected slice-turn batches. -/

@[expose] public section

namespace Rubik.Cube.StripEmission

open Network RectangleStage

structure Run where
  first : ℕ
  rest : List ℕ

def Run.records (r : Run) : List ℕ := r.first :: r.rest

/-- Collect consecutive equal masks in a single pass over the records. -/
def runs (cols : ℕ) : List ℕ → List Run
  | [] => []
  | k :: ks =>
    match runs cols ks with
    | [] => [⟨k, []⟩]
    | r :: rs => if k / cols = r.first / cols then ⟨k, r.records⟩ :: rs else ⟨k, []⟩ :: r :: rs

theorem runs_flatten (cols : ℕ) (xs : List ℕ) :
    (runs cols xs).flatMap Run.records = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases h : runs cols xs with _ | ⟨r, ys⟩
    · simp [h] at ih
      simp [runs, h, Run.records, ← ih]
    · have heq : runs cols (x :: xs) =
          if x / cols = r.first / cols then ⟨x, r.records⟩ :: ys else ⟨x, []⟩ :: r :: ys := by
        simp only [runs, h]
      rw [heq]
      have ih' := congrArg (List.cons x) ih
      simp only [h, List.flatMap_cons] at ih'
      by_cases he : x / cols = r.first / cols <;> simpa [he, Run.records] using ih'

theorem runs_homogeneous {cols : ℕ} {xs : List ℕ} {r : Run} (hr : r ∈ runs cols xs)
    {x : ℕ} (hx : x ∈ r.records) : x / cols = r.first / cols := by
  induction xs generalizing r with
  | nil => simp [runs] at hr
  | cons k ks ih =>
    rcases h : runs cols ks with _ | ⟨t, ts⟩
    · simp [runs, h] at hr
      subst r
      simpa [Run.records] using congrArg (fun v : ℕ => v / cols) (List.mem_singleton.mp hx)
    · by_cases he : k / cols = t.first / cols
      · simp only [runs, h, he, ite_true, List.mem_cons] at hr
        rcases hr with rfl | hr
        · simp only [Run.records, List.mem_cons] at hx
          rcases hx with rfl | hx | hx
          · rfl
          · rw [hx]
            exact he.symm
          · exact (ih (by simp [h]) (by simp [Run.records, hx])).trans he.symm
        · exact ih (by simp [h, hr]) hx
      · simp only [runs, h, he, ite_false, List.mem_cons] at hr
        rcases hr with rfl | hr
        · simp [Run.records] at hx
          subst x
          rfl
        · exact ih (by simp only [h, List.mem_cons]; exact hr) hx

theorem runs_length_le (cols : ℕ) (xs : List ℕ) : (runs cols xs).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rcases h : runs cols ks with _ | ⟨t, ts⟩
    · simp [runs, h]
    · rw [h] at ih
      by_cases he : k / cols = t.first / cols <;> simp [runs, h, he] at ih ⊢ <;> omega

theorem runs_masks_increasing (cols : ℕ) (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    (runs cols xs).Pairwise (fun a b => a.first / cols < b.first / cols) := by
  induction xs with
  | nil => simp [runs]
  | cons k ks ih =>
    obtain ⟨hbelow, horder⟩ := List.pairwise_cons.mp hs
    have hsorted := ih horder
    rcases h : runs cols ks with _ | ⟨t, ts⟩
    · simp [runs, h]
    · have ht : t.first ∈ ks := by
        rw [← runs_flatten cols ks, h]
        simp [Run.records]
      have hk : k / cols ≤ t.first / cols := Nat.div_le_div_right (hbelow _ ht)
      rw [h] at hsorted
      obtain ⟨hgreater, htTail⟩ := List.pairwise_cons.mp hsorted
      by_cases he : k / cols = t.first / cols
      · simp only [runs, h, he, ite_true]
        exact List.pairwise_cons.mpr ⟨fun a ha => (by rw [he]; exact hgreater a ha), htTail⟩
      · simp only [runs, h, he, ite_false]
        have hlt := lt_of_le_of_ne hk he
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hgreater, htTail⟩⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hlt
        · exact hlt.trans (hgreater a ha)

def maskRows {w m : ℕ} (rows : Fin w ↪ Fin m) (mask : ℕ) : Finset (Fin m) :=
  ((Finset.univ : Finset (Fin w)).filter fun i => mask.testBit i.val).map rows

def Run.columns (m : ℕ) (r : Run) : Finset (Fin m) :=
  if h : 0 < m then (r.records.map fun k => ⟨k % m, Nat.mod_lt _ h⟩).toFinset else ∅

theorem mem_maskRows {w m : ℕ} (rows : Fin w ↪ Fin m) (mask : ℕ) (i : Fin m) :
    i ∈ maskRows rows mask ↔ ∃ r, rows r = i ∧ mask.testBit r.val = true := by
  simp only [maskRows, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ => and_comm

theorem mem_columns {m : ℕ} (r : Run) (j : Fin m) :
    j ∈ r.columns m ↔ ∃ k ∈ r.records, k % m = j.val := by
  rw [Run.columns, dite_eq_left (Nat.zero_lt_of_lt j.isLt), List.mem_toFinset, List.mem_map]
  exact exists_congr fun k => and_congr_right' ⟨congrArg Fin.val, fun h => Fin.ext h⟩

def emit {M Q C : Type*} {m w : ℕ} {g : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage g) (rows : Fin w ↪ Fin m) (records : List ℕ) : List M :=
  (runs m records).flatMap fun r => stage.word (maskRows rows (r.first / m)) (r.columns m)

private theorem stripRecord_injective {w m : ℕ} (hit : Fin w → Fin m → Bool) :
    Function.Injective (stripRecord hit) := by
  intro i j h
  apply Fin.ext
  exact (stripRecord_column hit i).symm.trans
    ((congrArg (· % m) h).trans (stripRecord_column hit j))

private theorem record_nodup {w m : ℕ} (hit : Fin w → Fin m → Bool)
    (l : List ℕ) (h : l.Perm (stripRecords hit)) : l.Nodup :=
  h.nodup_iff.mpr ((List.nodup_finRange _).map (stripRecord_injective hit))

theorem strictly_sorted_records {w m : ℕ} (hit : Fin w → Fin m → Bool)
    {l : List ℕ} (hp : l.Perm (stripRecords hit)) (hs : l.Pairwise (· ≤ ·)) :
    l.Pairwise (· < ·) :=
  (hs.and (record_nodup hit l hp)).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem group_hit {w m : ℕ} (rows : Fin w ↪ Fin m) (hit : Fin w → Fin m → Bool)
    {l : List ℕ} (hp : l.Perm (stripRecords hit)) {r : Run} (hr : r ∈ runs m l)
    (i j : Fin m) :
    (i ∈ maskRows rows (r.first / m) ∧ j ∈ r.columns m) ↔
      stripRecord hit j ∈ r.records ∧ ∃ a, rows a = i ∧ hit a j = true := by
  rw [mem_maskRows, mem_columns]
  have hmember (v : ℕ) (hv : v ∈ r.records) : v ∈ l := by
    rw [← runs_flatten m l]
    exact List.mem_flatMap.mpr ⟨r, hr, hv⟩
  have hquot (a : Fin w) :
      (stripRecord hit j / m).testBit a.val = hit a j := by
    rw [stripRecord_mask]
    exact Network.getLsbD_pack (fun i => hit i j) a
  constructor
  · rintro ⟨⟨a, ha, hbit⟩, ⟨v, hv, hvj⟩⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp (hmember v hv))
    have hk : k = j := Fin.ext ((stripRecord_column hit k).symm.trans hvj)
    subst k
    refine ⟨hv, a, ha, ?_⟩
    rw [← hquot, runs_homogeneous hr hv]
    exact hbit
  · rintro ⟨hv, a, ha, hb⟩
    refine ⟨⟨a, ha, ?_⟩, stripRecord hit j, hv, stripRecord_column _ _⟩
    rw [← runs_homogeneous hr hv, hquot]
    exact hb

/-- A strip that excludes all diagonal cells gives disjoint row and column
sets in every run, including the run for the empty mask. -/
theorem run_disjoint {w m : ℕ} (rows : Fin w ↪ Fin m) (hit : Fin w → Fin m → Bool)
    (hdiag : ∀ a, hit a (rows a) = false) {l : List ℕ} (hp : l.Perm (stripRecords hit))
    {r : Run} (hr : r ∈ runs m l) :
    Disjoint (maskRows rows (r.first / m)) (r.columns m) := by
  rw [Finset.disjoint_left]
  intro j hj hk
  obtain ⟨_, a, heq, ha⟩ := (group_hit rows hit hp hr j j).mp ⟨hj, hk⟩
  rw [← heq, hdiag a] at ha
  exact Bool.false_ne_true ha

/-- The physical center planner's diagonal exclusion makes repair words
unnecessary for its actual sorted batches. -/
theorem emit_eq_batch_of_no_diagonal {m w : ℕ} (net : CertifiedSchedule)
    (t : {t : StageTemplate // t ∈ net.templates}) (rows : Fin w ↪ Fin m)
    (hit : Fin w → Fin m → Bool) (hdiag : ∀ a, hit a (rows a) = false)
    (l : List ℕ) (hp : l.Perm (stripRecords hit)) :
    emit (net.realize m t) rows l =
      (runs m l).flatMap fun r => batchWord
        (depthList (maskRows rows (r.first / m))) (depthList (r.columns m)) t.val.word := by
  unfold emit
  apply List.flatMap_congr
  intro r hr
  change correctedBatch (maskRows rows (r.first / m)) (r.columns m) t.val.word = _
  have hd := Finset.disjoint_iff_inter_eq_empty.mp (run_disjoint rows hit hdiag hp hr)
  simp [correctedBatch, hd]

/-- Emitting every run applies exactly one rectangle action to each selected
orbit in the strip, with the same batch words as the geometric certificate. -/
theorem execute_emit {M Q C : Type*} {m w : ℕ} {g : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage g) (rows : Fin w ↪ Fin m) (hit : Fin w → Fin m → Bool)
    (l : List ℕ) (hp : l.Perm (stripRecords hit)) (q : Q) (i j : Fin m) :
    g.cell (g.execute (emit stage rows l) q) i j =
      if ∃ a, rows a = i ∧ hit a j = true then stage.action (g.cell q i j) else g.cell q i j := by
  let k := stripRecord hit j
  let words (r : Run) := stage.word (maskRows rows (r.first / m)) (r.columns m)
  let active : Prop := ∃ a, rows a = i ∧ hit a j = true
  have hlocal (rs : List Run) (hsub : ∀ r ∈ rs, r ∈ runs m l)
      (hn : (rs.flatMap Run.records).Nodup) (q : Q) :
      g.cell (g.execute (rs.flatMap words) q) i j =
        if k ∈ rs.flatMap Run.records ∧ active then stage.action (g.cell q i j) else g.cell q i j := by
    induction rs generalizing q with
    | nil => simp [g.execute_nil]
    | cons r rs ih =>
      have hn' : (rs.flatMap Run.records).Nodup := List.Nodup.of_append_right hn
      rw [List.flatMap_cons, g.execute_append, ih (fun r hr => hsub r (by simp [hr])) hn']
      unfold words
      rw [stage.effect, if_congr (group_hit rows hit hp (hsub r (by simp)) i j) rfl rfl]
      let base := g.cell q i j
      let after := if k ∈ r.records ∧ active then stage.action base else base
      simp only [List.flatMap_cons, List.mem_append]
      change (if k ∈ rs.flatMap Run.records ∧ active then stage.action after else after) =
        if (k ∈ r.records ∨ k ∈ rs.flatMap Run.records) ∧ active then stage.action base else base
      by_cases hh : k ∈ r.records
      · have htail : k ∉ rs.flatMap Run.records := fun he =>
          (List.disjoint_left.mp (List.disjoint_of_nodup_append hn)) hh he
        by_cases ha : active <;> simp only [after, hh, htail, ha, true_and, false_and, true_or, ite_true, ite_false]
      · simp only [after, hh, false_and, false_or, ite_false]
  have hnodup : ((runs m l).flatMap Run.records).Nodup := by rw [runs_flatten]; exact record_nodup hit l hp
  have hk : k ∈ l := hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange j))
  have h := hlocal (runs m l) (fun _ h => h) hnodup q
  rw [runs_flatten] at h
  simpa [emit, words, active, hk] using h

/-- Each run incurs one fixed and one row charge. The column charges sum
to at most the number of packed records. -/
theorem emit_length_le {M Q C : Type*} {m w : ℕ} {g : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage g) (rows : Fin w ↪ Fin m) (l : List ℕ) :
    (emit stage rows l).length ≤
      (runs m l).length * (stage.fixed + stage.rowCost * w) + stage.columnCost * l.length := by
  let word (r : Run) := stage.word (maskRows rows (r.first / m)) (r.columns m)
  let cost := stage.fixed + stage.rowCost * w
  have hword (r : Run) : (word r).length ≤ cost + stage.columnCost * r.records.length := by
    have hrows : (maskRows rows (r.first / m)).card ≤ w := by
      rw [maskRows, Finset.card_map]
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ ((Finset.univ : Finset (Fin w)).filter fun i => (r.first / m).testBit i.val)
    have hcols : (r.columns m).card ≤ r.records.length := by
      by_cases hm : 0 < m
      · rw [Run.columns, dite_eq_left hm]
        exact (List.toFinset_card_le _).trans_eq (List.length_map _)
      · simp [Run.columns, hm]
    exact (stage.length_le _ _).trans (by
      change _ ≤ stage.fixed + stage.rowCost * w + stage.columnCost * r.records.length
      gcongr)
  have h (rs : List Run) : (rs.flatMap word).length ≤
      rs.length * cost + stage.columnCost * (rs.flatMap Run.records).length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.mul_add]
      have hh := hword r
      omega
  unfold emit
  simpa only [runs_flatten, word, cost] using h (runs m l)

/-- A genuinely sorted strip has at most one run for each mask value,
and every mask fits in the width of the strip. -/
theorem runs_length_le_pow {m w : ℕ} (hit : Fin w → Fin m → Bool)
    (l : List ℕ) (hperm : l.Perm (stripRecords hit)) (hsorted : l.Pairwise (· ≤ ·)) :
    (runs m l).length ≤ 2 ^ w := by
  let keys := (runs m l).map fun r => r.first / m
  have hkeys : keys.Nodup := by
    apply List.Pairwise.imp (R := (· < ·)) (fun h => ne_of_lt h)
    exact List.pairwise_map.mpr (runs_masks_increasing m l hsorted)
  have hsubset : keys.toFinset ⊆ Finset.range (2 ^ w) := by
    intro k hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    have hfirst : r.first ∈ l := by
      rw [← runs_flatten m l]
      exact List.mem_flatMap.mpr ⟨r, hr, by simp [Run.records]⟩
    obtain ⟨j, _, hj⟩ := List.mem_map.mp (hperm.mem_iff.mp hfirst)
    rw [Finset.mem_range, ← hj, stripRecord_mask]
    exact (Network.pack (fun i => hit i j)).isLt
  have h := Finset.card_le_card hsubset
  simpa [keys, List.toFinset_card_of_nodup hkeys] using h

theorem emit_sorted_length_le {M Q C : Type*} {m w : ℕ} {g : Grid M Q C (Fin m) (Fin m)}
    (stage : RectangleStage g) (rows : Fin w ↪ Fin m) (hit : Fin w → Fin m → Bool)
    (l : List ℕ) (hp : l.Perm (stripRecords hit)) (hs : l.Pairwise (· ≤ ·)) :
    (emit stage rows l).length ≤ (stage.fixed + stage.rowCost * w) * 2 ^ w + stage.columnCost * m := by
  have hlen : l.length = m := by simpa [stripRecords] using hp.length_eq
  have hl := emit_length_le stage rows l
  rw [hlen] at hl
  rw [Nat.mul_comm _ (2 ^ w)]
  exact hl.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (runs_length_le_pow hit l hp hs)) _)

theorem emit_preserves_exceptional {m w : ℕ} (net : CertifiedSchedule)
    (t : {t : StageTemplate // t ∈ net.templates}) (rows : Fin w ↪ Fin m) (l : List ℕ)
    (i : Fin m) (p : Sticker m) (hp : OneDepth i.succ p) (q : State m) :
    execute (emit (net.realize m t) rows l) q p = q p := by
  obtain ⟨s, rfl⟩ := liftOne_surjective_on i.succ p hp
  have h (rs : List Run) :
      eval (projectMove i.succ)
        (rs.flatMap fun r => (net.realize m t).word (maskRows rows (r.first / m)) (r.columns m)) = 1 := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons, eval_append, ih, one_mul]
      exact eval_projectCorrectedBatch i _ _ _ (List.all_eq_true.mp net.quiet _ t.property)
  have he := liftOne_projectWord (Fin.succ_ne_zero i) (emit (net.realize m t) rows l) s
  rw [show eval (projectMove i.succ) (emit (net.realize m t) rows l) = 1 from h _,
    Equiv.Perm.one_apply] at he
  exact congrArg q ((Equiv.symm_apply_eq _).mpr he)

end Rubik.Cube.StripEmission
