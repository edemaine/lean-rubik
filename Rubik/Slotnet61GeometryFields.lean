module

public import Rubik.Slotnet61GeometryEnumeration
public import Rubik.Slotnet61SelectorInit
import Mathlib.Tactic

/-! Evaluate the geometry-only fields of a trial without indexing a list
or constructing the event's row set. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.GeometryEnumeration

open IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

abbrev Trial (m : ℕ) := (Block m × Fin m) × Fin letters

/-- The outer loop scans blocks, the next loop visits the incident columns,
and the inner loop walks a fixed list of column-letter ranks. -/
def trials {m d : ℕ} (hd : d ≤ m) (u W : ℕ) (j : Fin m) (ranks : List (Fin letters)) : List (Trial m) :=
  (blocks hd u W).flatMap fun b =>
    (b.columnsAt d W j).flatMap fun c => ranks.map fun k => ((b, c), k)

noncomputable def columnRanks (rank : EvenWires ≃ Fin letters) : List (Fin letters) :=
  (Finset.univ : Finset EvenWires).toList.map rank

def Trial.entryRank {m : ℕ} (t : Trial m) : Entry m × Fin letters :=
  (t.1.1.toEntry t.1.2, t.2)

theorem trials_eq {m d : ℕ} (hd : d ≤ m) (u : ℕ) {W : ℕ} (hW : 0 < W)
    (j : Fin m) (rank : EvenWires ≃ Fin letters) :
    (trials hd u W j (columnRanks rank)).map Trial.entryRank =
      (trialList (gridSelection u W (activeDepths m d)) j).map fun (e, c) => (e, rank c) := by
  simp only [trials, trialList, List.map_flatMap, ← depthEntries_eq hd u hW, depthEntries, List.flatMap_assoc]
  apply List.flatMap_congr
  intro b _
  simp only [Block.atDepth, List.flatMap_map]
  apply List.flatMap_congr
  intro c _
  simp only [columnRanks, List.map_map, Function.comp_def, Trial.entryRank]

theorem trials_length {m d : ℕ} (hd : d ≤ m) (u : ℕ) {W : ℕ} (hW : 0 < W)
    (j : Fin m) (rank : EvenWires ≃ Fin letters) :
    (trials hd u W j (columnRanks rank)).length = termCount (gridSelection u W (activeDepths m d)) j := by
  simpa only [List.length_map, termCount] using congrArg List.length (trials_eq hd u hW j rank)

/-- The score weight is supplied by a table indexed by stage and height.
All other fields use a fixed number of word operations. -/
def selectorWords (m raw table origin depth candidate terms offset stage first column columnRank score : ℕ) :
    List ℕ :=
  let orbit := raw + 24 * (column * m + depth)
  let cache := cacheStart origin m + ((stage * m + first) * m + column) * letters + columnRank
  let chosen := if column = depth then origin + 4 * m + candidate else origin + 3 * m + column
  let termBase := termStart origin m + depth * (4 * depthCapacity m)
  let selectorBase := selectorStart origin m + depth * (2 * depthCapacity m)
  let p := DepthSelection.termBase termBase terms candidate + 4 * offset
  let s := DepthSelection.selectorBase selectorBase terms candidate + 2 * offset
  [0, 24, orbit + 23, 1, 6, 0, (decide (depth < column)).toNat, columnRank, candidate, letters,
    6 ^ 24, table, p, s, cache, chosen, columnRank, (decide (column ≠ depth)).toNat, score,
    stage, unset (Fin.ofNat 61 stage), on, off, 1, 2]

theorem selectorWords_eq {m u raw table origin : ℕ} {bs : List (SelectionBlock m)}
    (rank : EvenWires ≃ Fin letters) (idx : SelectorInit.Index bs)
    (b : Block m) (c : Fin m) (hh : 0 < b.interval.height)
    (he : (idx.entryRank rank).1 = b.toEntry c) :
    let columnRank := (idx.entryRank rank).2.val
    let score := weight (11440 * u) b.interval.height (substripLimit b.stage u)
    selectorWords m raw table origin idx.depth.val idx.candidate.val (termCount bs idx.depth)
      idx.term.val b.stage.val b.interval.first c.val columnRank score =
      (SelectorInit.fields u raw table origin rank idx).map Prod.snd := by
  have hfirst : (firstRow (b.toEntry c)).val = b.interval.first :=
    firstRow_interval b.interval.fit hh _ rfl
  have hcard : (b.toEntry c).rows.card = b.interval.height := by
    simp only [Block.toEntry, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hs : Fin.ofNat 61 b.stage.val = b.stage := Fin.ext (Nat.mod_eq_of_lt b.stage.isLt)
  have hc : ((rank (rank.symm (idx.entryRank rank).2)).val) = (idx.entryRank rank).2.val := by
    rw [Equiv.apply_symm_apply]
  have hcol : ((b.toEntry c).column = idx.depth) = (c.val = idx.depth.val) := by
    exact propext Fin.ext_iff
  have hlt : (idx.depth < (b.toEntry c).column) = (idx.depth.val < c.val) := rfl
  simp only [selectorWords, SelectorInit.fields, he, hcard, hs, List.map_cons, List.map_nil,
    Layout.choiceFor, Layout.termPtr, Layout.selectorPtr, layout, cacheIndex, hfirst, hcol, hc, hlt,
    ne_eq, Nat.add_assoc]
  rfl

/-- Produce one descriptor for each traversed trial, without a lookup in the
global incidence list. The table argument supplies the shared stage weights. -/
def trialDescriptors {m : ℕ} (raw table origin : ℕ) (j : Fin m) (candidate : Fin letters)
    (rs : List (Trial m)) (weights : Fin 61 → ℕ → ℕ) : List (List ℕ) :=
  let terms := rs.length
  rs.zipIdx.map fun (t, k) =>
    let ((b, c), letter) := t
    selectorWords m raw table origin j.val candidate.val terms k b.stage.val b.interval.first
      c.val letter.val (weights b.stage b.interval.height)

@[simp] theorem trialDescriptors_length {m : ℕ} (raw table origin : ℕ) (j : Fin m) (i : Fin letters)
    (rs : List (Trial m)) (weights : Fin 61 → ℕ → ℕ) :
    (trialDescriptors raw table origin j i rs weights).length = rs.length := by
  simp only [trialDescriptors, List.length_map, List.length_zipIdx]

theorem trialDescriptors_get {m d u W raw table origin : ℕ} (hd : d ≤ m) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (idx : SelectorInit.Index (gridSelection u W (activeDepths m d))) :
    let rs := trials hd u W idx.depth (columnRanks rank)
    let ws := trialDescriptors raw table origin idx.depth idx.candidate rs
      (fun s h => weight (11440 * u) h (substripLimit s u))
    ws[idx.term.val]'(by rw [trialDescriptors_length, trials_length hd u hW]; exact idx.term.isLt) =
      (SelectorInit.fields u raw table origin rank idx).map Prod.snd := by
  let rs := trials hd u W idx.depth (columnRanks rank)
  have hn : rs.length = termCount (gridSelection u W (activeDepths m d)) idx.depth :=
    trials_length hd u hW idx.depth rank
  have hk : idx.term.val < rs.length := by rw [hn]; exact idx.term.isLt
  let t := rs[idx.term.val]
  have heq : t.entryRank = idx.entryRank rank := by
    have h := congrArg (fun xs => xs[idx.term.val]?) (trials_eq hd u hW idx.depth rank)
    change (rs.map Trial.entryRank)[idx.term.val]? = _ at h
    let es := trialList (gridSelection u W (activeDepths m d)) idx.depth
    have he : idx.term.val < es.length := idx.term.isLt
    change t.entryRank = (es[idx.term.val].1, rank es[idx.term.val].2)
    simpa only [t, es, List.getElem?_map, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem he, Option.map_some, Option.some.injEq] using h
  have ht : t ∈ rs := List.getElem_mem hk
  obtain ⟨b, hb, hcol⟩ := List.mem_flatMap.mp ht
  obtain ⟨c, _, hrank⟩ := List.mem_flatMap.mp hcol
  obtain ⟨r, _, htr⟩ := List.mem_map.mp hrank
  have hentry : (idx.entryRank rank).1 = b.toEntry c := by
    rw [← heq, ← htr]
    rfl
  have hletter : (idx.entryRank rank).2.val = r.val := by
    rw [← heq, ← htr]
    rfl
  have hval := selectorWords_eq (u := u) (raw := raw) (table := table) (origin := origin)
    rank idx b c (block_height_pos hb) hentry
  change (trialDescriptors raw table origin idx.depth idx.candidate rs
    (fun s h => weight (11440 * u) h (substripLimit s u)))[idx.term.val]'(by rwa [trialDescriptors_length]) = _
  have hget : rs[idx.term.val] = ((b, c), r) := htr.symm
  simpa only [trialDescriptors, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hn, hget, hletter] using hval

/-- Visit the cache by block, column, and letter rank. The value is looked up
in the product table shared by all blocks of the same stage and height. -/
def cacheWrites {m d : ℕ} (hd : d ≤ m) (u W origin : ℕ) (products : Fin 61 → ℕ → ℕ) :
    List (ℕ × ℕ) :=
  (blocks hd u W).flatMap fun b =>
    (BlockRecords.outside m d W b.strip).flatMap fun c =>
      (List.finRange letters).map fun k =>
        (cacheStart origin m + ((b.stage.val * m + b.interval.first) * m + c.val) * letters + k.val,
          products b.stage b.interval.height)

theorem cacheWrites_spec {m d u W origin : ℕ} (hd : d ≤ m) (hW : 0 < W)
    (rank : EvenWires ≃ Fin letters) (addr value : ℕ) :
    (addr, value) ∈ cacheWrites hd u W origin (fun s h => unset s ^ h) ↔
      ∃ e ∈ entries (gridSelection u W (activeDepths m d)), ∃ c : EvenWires,
        addr = (layout origin rank).cache (e, c) ∧ value = unset e.stage ^ e.rows.card := by
  have hfields (b : Block m) (hb : b ∈ blocks hd u W) (j : Fin m) (k : Fin letters) :
      (layout origin rank).cache (b.toEntry j, rank.symm k) =
        cacheStart origin m + ((b.stage.val * m + b.interval.first) * m + j.val) * letters + k.val ∧
      unset (b.toEntry j).stage ^ (b.toEntry j).rows.card = unset b.stage ^ b.interval.height := by
    have hf : (firstRow (b.toEntry j)).val = b.interval.first :=
      firstRow_interval b.interval.fit (block_height_pos hb) _ rfl
    constructor
    · simp only [layout, cacheIndex, Equiv.apply_symm_apply, hf, Nat.add_assoc]
      rfl
    · simp only [Block.toEntry, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [← blocks_eq hd u hW]
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, _, he⟩ := List.mem_map.mp h
    have hmem : b.toEntry j ∈ entries ((blocks hd u W).map (Block.toSelectionBlock d W)) :=
      List.mem_flatMap.mpr ⟨b.toSelectionBlock d W, List.mem_map_of_mem hb,
        List.mem_map.mpr ⟨j, hj, rfl⟩⟩
    have hv := hfields b hb j k
    exact ⟨_, hmem, rank.symm k, (congrArg Prod.fst he).symm.trans hv.1.symm,
      (congrArg Prod.snd he).symm.trans hv.2.symm⟩
  · rintro ⟨e, he, c, rfl, rfl⟩
    obtain ⟨b', hb', he'⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he'
    refine List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨j, hj, ?_⟩⟩
    have hv := hfields b hb j (rank c)
    rw [Equiv.symm_apply_apply] at hv
    exact List.mem_map.mpr ⟨rank c, List.mem_finRange _, Prod.ext hv.1.symm hv.2.symm⟩

/-- The first-row address determines the height used by a cache entry.
Computing the height does not require recovering the row set. -/
theorem cacheHeight_eqFor {m d W : ℕ} (stages : List (Fin 61)) (width : Fin 61 → ℕ) (hw : ∀ i, 0 < width i) (hd : d ≤ m) (hW : 0 < W)
    (e : Entry m) (he : e ∈ entries (gridSelectionFor stages width W (activeDepths m d))) :
    rowBlockHeight d W (width e.stage) (firstRow e).val = e.rows.card := by
  rw [← blocks_eqFor stages hd width hW] at he
  obtain ⟨bs, hbs, he⟩ := List.mem_flatMap.mp he
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbs
  obtain ⟨c, _, heq⟩ := List.mem_map.mp he
  have he' : e = b.toEntry c := heq.symm
  subst e
  have hh : 0 < b.interval.height := block_height_posFor stages hb
  have hf : (firstRow (b.toEntry c)).val = b.interval.first := firstRow_interval b.interval.fit hh _ rfl
  have hcard : (b.toEntry c).rows.card = b.interval.height := by
    simp only [Block.toEntry, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  obtain ⟨k, _, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨s, _, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨interval, hinterval, rfl⟩ := List.mem_map.mp hb
  have hmem := (List.mem_filter.mp hinterval).1
  let r := firstRow ((⟨k, s, interval⟩ : Block m).toEntry c)
  have hrval : r.val = interval.first := hf
  have hr : r.succ ∈ interval.rows :=
    (interval.mem_rows r).mpr (by rw [hrval]; exact ⟨le_rfl, Nat.lt_add_of_pos_right hh⟩)
  obtain ⟨_, hstrip⟩ := stripBlocks_member hd hW _ _ _ hmem r hr
  obtain ⟨j, hj⟩ := List.mem_ofFn.mp (show interval ∈
    List.ofFn (fun j : Fin (stripHeight d W k / width s + 1) =>
      (⟨substripStart (stripStart d W k) (width s) j.val,
        substripHeight (stripHeight d W k) (width s) j.val,
        substrip_fit (stripHeight_fit hd) (Nat.le_of_lt_succ j.isLt)⟩ : SubstripInterval m)) from hmem)
  have hfirst := congrArg SubstripInterval.first hj
  have hheight := congrArg SubstripInterval.height hj
  change substripStart (stripStart d W k) (width s) j.val = interval.first at hfirst
  change substripHeight (stripHeight d W k) (width s) j.val = interval.height at hheight
  have hidx : rowBlockIndex d W (width s) r.val = j.val := by
    unfold rowBlockIndex
    rw [hstrip, hrval, ← hfirst]
    simp only [substripStart, Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel _ (hw s)
  change rowBlockHeight d W (width s) r.val = ((⟨k, s, interval⟩ : Block m).toEntry c).rows.card
  rw [hcard, ← hheight]
  unfold rowBlockHeight
  rw [hidx, hstrip]

theorem cacheHeight_eq {m d u W : ℕ} (hd : d ≤ m) (hu : 0 < u) (hW : 0 < W)
    (e : Entry m) (he : e ∈ entries (gridSelection u W (activeDepths m d))) :
    rowBlockHeight d W (substripWidth e.stage u) (firstRow e).val = e.rows.card :=
  cacheHeight_eqFor sparseStages (fun i => substripWidth i u) (fun i => substripWidth_pos i hu) hd hW e he

end Rubik.Cube.Slotnet61.GeometryEnumeration
