module

public import Rubik.Slotnet61RunEmission
import Mathlib.Tactic

/-! Interpret the runs of the sorted RAM records as the occupied settings
of a sub-strip with an arbitrary list of outside columns. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RunEmission

open StripEmission Network

variable {m h : ℕ}

def allRows (rows : Fin h ↪ Fin m) : List (Fin (m + 1)) :=
  depthList (Finset.univ.map rows)

def groups (rows : Fin h ↪ Fin m) (keys : List ℕ) : Groups m :=
  (runs m keys).map fun r => ((depthList (maskRows rows (r.first / m))).toFinset, depthList (r.columns m))

private theorem run_columns_eq (hm : 0 < m) {keys : List ℕ} (hs : keys.Pairwise (· < ·))
    {r : Run} (hr : r ∈ runs m keys) :
    depthList (r.columns m) = ColumnTurnsRAM.columnDepths hm r.records := by
  let col (k : ℕ) : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
  have hstrict : (r.records.map col).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply (hs.sublist (run_records_sublist m hr)).imp_of_mem
    intro x y hx hy hxy
    have hq := (runs_homogeneous hr hx).trans (runs_homogeneous hr hy).symm
    have hx' := Nat.div_add_mod x m
    have hy' := Nat.div_add_mod y m
    rw [hq] at hx'
    change x % m < y % m
    omega
  have hsort := (List.toFinset_sort _ (hstrict.imp fun hab => ne_of_lt hab)).mpr
    (hstrict.imp le_of_lt)
  simp only [Run.columns, dite_eq_left hm, depthList]
  change (r.records.map col).toFinset.sort.map Fin.succ = _
  rw [hsort]
  simp only [ColumnTurnsRAM.columnDepths, List.map_map]
  rfl

private theorem depth_membership {S : Finset (Fin m)} (i : Fin (m + 1)) :
    i ∈ (depthList S).toFinset ↔ ∃ j ∈ S, j.succ = i := by
  simp [depthList]

private theorem mask_setting (rows : Fin h ↪ Fin m)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (c : Fin m) :
    (depthList (maskRows rows (stripRecord (fun i j => choice j.succ (rows i).succ) c / m))).toFinset =
      OneTurnStage.columnSetting (allRows rows) choice c.succ := by
  ext d
  simp only [depth_membership, mem_maskRows]
  rw [OneTurnStage.columnSetting, Finset.mem_filter, allRows, depth_membership]
  constructor
  · rintro ⟨j, ⟨i, rfl, hbit⟩, rfl⟩
    refine ⟨⟨rows i, by simp, rfl⟩, ?_⟩
    rw [stripRecord_mask] at hbit
    change (pack (fun a => choice c.succ (rows a).succ)).getLsbD i.val = true at hbit
    rwa [Network.getLsbD_pack] at hbit
  · rintro ⟨⟨j, hj, rfl⟩, hbit⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    refine ⟨rows i, ⟨i, rfl, ?_⟩, rfl⟩
    rw [stripRecord_mask]
    change (pack (fun a => choice c.succ (rows a).succ)).getLsbD i.val = true
    rw [Network.getLsbD_pack]
    exact hbit

theorem groups_spec (hm : 0 < m) (rows : Fin h ↪ Fin m) (cols : List (Fin m))
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (keys : List ℕ)
    (hp : keys.Perm (cols.map (stripRecord fun i j => choice j.succ (rows i).succ)))
    (hs : keys.Pairwise (· < ·)) :
    OneTurnStrip.ColumnGroups (OneTurnStage.columnSetting (allRows rows) choice) (cols.map Fin.succ)
      (groups rows keys) ∧ ∀ g ∈ groups rows keys, g.2 ≠ [] := by
  let hit (i : Fin h) (c : Fin m) := choice c.succ (rows i).succ
  let rs := runs m keys
  let item (r : Run) := ((depthList (maskRows rows (r.first / m))).toFinset, depthList (r.columns m))
  let decode (k : ℕ) : Fin (m + 1) := (⟨k % m, Nat.mod_lt _ hm⟩ : Fin m).succ
  have hval (r : Run) (hr : r ∈ rs) (k : ℕ) (hk : k ∈ r.records) :
      ∃ c ∈ cols, k = stripRecord hit c := by
    have hk' : k ∈ keys := by
      rw [← runs_flatten m keys]
      exact List.mem_flatMap.mpr ⟨r, hr, hk⟩
    obtain ⟨c, hc, he⟩ := List.mem_map.mp (hp.mem_iff.mp hk')
    exact ⟨c, hc, he.symm⟩
  have hcols (r : Run) (hr : r ∈ rs) : (item r).2 = r.records.map decode :=
    run_columns_eq hm hs hr
  have hdecode (c : Fin m) : decode (stripRecord hit c) = c.succ := by
    apply congrArg Fin.succ
    exact Fin.ext (stripRecord_column hit c)
  have hkey (r : Run) (hr : r ∈ rs) (k : ℕ) (hk : k ∈ r.records) :
      OneTurnStage.columnSetting (allRows rows) choice (decode k) = (item r).1 := by
    obtain ⟨c, _, rfl⟩ := hval r hr k hk
    have hq := runs_homogeneous hr hk
    rw [hdecode, ← mask_setting rows choice c]
    change (depthList (maskRows rows (stripRecord hit c / m))).toFinset =
      (depthList (maskRows rows _)).toFinset
    rw [hq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · change ((rs.map item).map Prod.fst).Nodup
    rw [List.map_map]
    change List.Pairwise (· ≠ ·) _
    rw [List.pairwise_map]
    apply ((runs_masks_increasing m keys (hs.imp le_of_lt))).imp_of_mem
    intro r s hr hs' hlt he
    obtain ⟨c, _, hc⟩ := hval r hr r.first (by simp [Run.records])
    obtain ⟨d, _, hd⟩ := hval s hs' s.first (by simp [Run.records])
    have hsetting : OneTurnStage.columnSetting (allRows rows) choice c.succ =
        OneTurnStage.columnSetting (allRows rows) choice d.succ := by
      have hl := hkey r hr r.first (by simp [Run.records])
      have hh := hkey s hs' s.first (by simp [Run.records])
      rw [hc, hdecode] at hl
      rw [hd, hdecode] at hh
      exact hl.trans (he.trans hh.symm)
    have hb (i : Fin h) : hit i c = hit i d := by
      have hi : (rows i).succ ∈ allRows rows := by
        rw [allRows, mem_depthList]
        simp
      have hiff := Finset.ext_iff.mp hsetting (rows i).succ
      simp only [OneTurnStage.columnSetting, Finset.mem_filter, List.mem_toFinset, hi, true_and] at hiff
      exact Bool.eq_iff_iff.mpr hiff
    have he' : (fun i => hit i c) = fun i => hit i d := funext hb
    rw [hc, hd, stripRecord_mask, stripRecord_mask, he'] at hlt
    exact (lt_irrefl _ hlt)
  · change ((rs.map item).flatMap Prod.snd).Perm (cols.map Fin.succ)
    rw [List.flatMap_map]
    have he : (rs.flatMap fun r => (item r).2) = rs.flatMap (fun r => r.records.map decode) :=
      List.flatMap_congr (fun r hr => hcols r hr)
    rw [he, ← List.map_flatMap, runs_flatten]
    have hd := hp.map decode
    rwa [List.map_map, show decode ∘ stripRecord hit = Fin.succ from funext hdecode] at hd
  · intro g hg c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    rw [hcols r hr] at hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact hkey r hr k hk
  · intro g hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hg
    rw [hcols r hr]
    simp [Run.records]

private theorem sorted_depthList (S : Finset (Fin m)) : (depthList S).Pairwise (· ≤ ·) := by
  unfold depthList
  apply (Finset.pairwise_sort ..).map
  intro a b hab
  change a.val + 1 ≤ b.val + 1
  exact Nat.succ_le_succ hab

private theorem restrictRows_eq {A B : Finset (Fin m)} (h : A ⊆ B) :
    ((depthList B).filter fun r => decide (r ∈ (depthList A).toFinset)) = depthList A := by
  have hn := (depthList_nodup B).filter (fun r => decide (r ∈ (depthList A).toFinset))
  have hp : ((depthList B).filter fun r => decide (r ∈ (depthList A).toFinset)).Perm (depthList A) := by
    apply (List.perm_ext_iff_of_nodup hn (depthList_nodup A)).mpr
    intro d
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_toFinset]
    refine ⟨And.right, fun hd => ⟨?_, hd⟩⟩
    obtain ⟨i, hi, rfl⟩ := (depth_membership d).mp (List.mem_toFinset.mpr hd)
    exact (mem_depthList B i).mpr (h hi)
  exact hp.eq_of_pairwise' ((sorted_depthList B).filter _) (sorted_depthList A)

def stripMoves (rows : Fin h ↪ Fin m) (t : OneTurnStage) (keys : List ℕ) : List (Move m) :=
  let setup := batchWord (allRows rows) [] t.baseline
  setup ++ runMoves rows t keys ++ undo inverse setup

theorem stripMoves_eval (hm : 2 ≤ m) (rows : Fin h ↪ Fin m) (cols : List (Fin m))
    (t : OneTurnStage) (ht : OneTurnStage.Projection.ReferenceShape t)
    (hd : List.Disjoint (allRows rows) (cols.map Fin.succ))
    (hi : eval permutation (batchWord (m := 2) [] [] t.switch) = 1)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (keys : List ℕ)
    (hp : keys.Perm (cols.map (stripRecord fun i c => choice c.succ (rows i).succ)))
    (hs : keys.Pairwise (· < ·)) :
    eval permutation (stripMoves rows t keys) = eval permutation (groupedStripWord t (allRows rows) (groups rows keys)) := by
  have hgroup := (groups_spec (by omega : 0 < m) rows cols choice keys hp hs).1
  rw [← batchedGroupedWord_eval hm t (allRows rows) (cols.map Fin.succ) (groups rows keys)
    (depthList_nodup _) (depthList_nonzero _) (by simp [Fin.succ_ne_zero]) hd hgroup.covers hi]
  simp only [stripMoves, batchedGroupedWord, eval_append, runMoves, groups, List.flatMap_map]
  congr 2
  apply OneTurnSchedule.eval_flatMap_congr
  intro r _
  have hh : maskRows rows (r.first / m) ⊆ Finset.univ.map rows :=
    Finset.map_subset_map.mpr (Finset.filter_subset ..)
  rw [show ((allRows rows).filter fun a =>
      decide (a ∈ (depthList (maskRows rows (r.first / m))).toFinset)) =
        depthList (maskRows rows (r.first / m)) from restrictRows_eq hh]
  exact runTemplate_eval t ht _ _ (depthList_nodup _) (depthList_nodup _)

theorem allRows_length (rows : Fin h ↪ Fin m) : (allRows rows).length = h := by
  simp [allRows, depthList]

/-- Each occupied mask needs one switch template. The empty block has only
one mask and can pay for its outer-only switch separately. -/
theorem stripMoves_length_le_of_cover (hm : 0 < m) (rows : Fin h ↪ Fin m) (cols : List (Fin m))
    (t : OneTurnStage) (ht : OneTurnStage.Projection.ReferenceShape t)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (keys : List ℕ)
    (hp : keys.Perm (cols.map (stripRecord fun i c => choice c.succ (rows i).succ)))
    (hs : keys.Pairwise (· < ·)) (B K : ℕ)
    (hB : t.baseline.length ≤ B) (hK : t.switch.length ≤ K)
    (patterns : List (Finset (Fin (m + 1))))
    (cover : ∀ c ∈ cols.map Fin.succ, OneTurnStage.columnSetting (allRows rows) choice c ∈ patterns) :
    (stripMoves rows t keys).length ≤
      cols.length + 2 * B * (h + 1) + patterns.length * (4 * K * h) + 2 * K := by
  let rs := runs m keys
  obtain ⟨hg, hnonempty⟩ := groups_spec hm rows cols choice keys hp hs
  have hgroups : rs.length ≤ patterns.length := by
    have hsub : ((groups rows keys).map Prod.fst).Subperm patterns := by
      apply List.subperm_of_subset hg.distinct
      intro p h
      obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp h
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hnonempty g hmem)
      rw [← hg.same g hmem c hc]
      exact cover _
        (hg.covers.mem_iff.mp (List.mem_flatMap.mpr ⟨g, hmem, hc⟩))
    simpa only [groups, List.length_map] using hsub.length_le
  have hrows (mask : ℕ) : (depthList (maskRows rows mask)).length ≤ h := by
    simp only [depthList, List.length_map, Finset.length_sort, maskRows, Finset.card_map]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin h)
  have hcolSum : (rs.map fun r => (depthList (r.columns m)).length).sum = cols.length := by
    simpa only [groups, List.length_flatMap, List.map_map, Function.comp_def, List.length_map] using hg.covers.length_eq
  have hswitch : rs.length * (2 * K * (h + 1)) ≤ patterns.length * (4 * K * h) + 2 * K := by
    by_cases hn : h = 0
    · have he : allRows rows = [] := List.length_eq_zero_iff.mp ((allRows_length rows).trans hn)
      have hzero : ∀ g ∈ groups rows keys, g.1 = ∅ := by
        intro g hmem
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hnonempty g hmem)
        rw [← hg.same g hmem c hc, OneTurnStage.columnSetting, he]
        simp
      have hle : ((groups rows keys).map Prod.fst).length ≤ ([∅] : List (Finset (Fin (m + 1)))).length :=
        (List.subperm_of_subset hg.distinct (by
          intro p hmem
          obtain ⟨g, h', rfl⟩ := List.mem_map.mp hmem
          simp [hzero g h'])).length_le
      have hrs : rs.length ≤ 1 := by simpa only [groups, List.length_map, List.length_singleton] using hle
      simpa [hn] using Nat.mul_le_mul_right (2 * K) hrs
    · have hh : h + 1 ≤ 2 * h := by omega
      calc
        _ ≤ patterns.length * (2 * K * (2 * h)) :=
          Nat.mul_le_mul hgroups (Nat.mul_le_mul_left _ hh)
        _ ≤ patterns.length * (4 * K * h) + 2 * K := by
          rw [show 2 * K * (2 * h) = 4 * K * h by ring]
          exact Nat.le_add_right ..
  have hrun : (runMoves rows t keys).length ≤
      cols.length + rs.length * (2 * K * (h + 1)) := by
    rw [runMoves, List.length_flatMap]
    calc
      _ ≤ (rs.map fun r => (depthList (r.columns m)).length + 2 * K * (h + 1)).sum := by
        apply List.sum_le_sum
        intro r _
        exact (runTemplate_length_le t ht _ _ hK).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hrows _) 1)) _)
      _ = _ := by rw [List.sum_map_add, hcolSum]; simp
  have hbase : (batchWord (allRows rows) [] t.baseline).length ≤ B * (h + 1) := by
    rw [batchWord_length, allRows_length]
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.mul_succ]
    exact (Nat.add_le_add (List.countP_le_length.trans hB)
      (Nat.mul_le_mul_right _ (List.countP_le_length.trans hB))).trans_eq (Nat.add_comm _ _)
  change (stripMoves rows t keys).length ≤
    cols.length + 2 * B * (h + 1) + patterns.length * (4 * K * h) + 2 * K
  simp only [stripMoves, List.length_append, undo_length, Nat.mul_assoc]
  rw [← Nat.mul_assoc 4 K h]
  omega

theorem stripMoves_length_le (hm : 0 < m) (rows : Fin h ↪ Fin m) (cols : List (Fin m))
    (t : OneTurnStage) (ht : OneTurnStage.Projection.ReferenceShape t)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (keys : List ℕ)
    (hp : keys.Perm (cols.map (stripRecord fun i c => choice c.succ (rows i).succ)))
    (hs : keys.Pairwise (· < ·)) (cutoff B K : ℕ)
    (hB : t.baseline.length ≤ B) (hK : t.switch.length ≤ K) :
    let patterns := OneTurnStage.sparsePatterns (allRows rows) (cols.map Fin.succ) cutoff choice
    (stripMoves rows t keys).length ≤
      cols.length + 2 * B * (h + 1) + patterns.length * (4 * K * h) + 2 * K := by
  exact stripMoves_length_le_of_cover hm rows cols t ht choice keys hp hs B K hB hK _
    (fun c hc => OneTurnStage.sparsePatterns_complete _ _ _ _ _ hc)

end Rubik.Cube.Slotnet61.RunEmission
