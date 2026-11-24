module

public import Rubik.OddHTMExpandedCover
public import Rubik.OddHTMJobCountLemmas
public meta import Rubik.OddHTMExpandedCover
public meta import Rubik.OddHTMJobCount
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic

/-! The count of selected canonical jobs is the cardinality required by the
certificate criterion for the diameter bound. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

theorem isSelectedCanonicalJob_iff {k : CoverKey × TwistKey} (hk : ValidPackedKey k) :
    IsSelectedCanonicalJob k ↔
      publishedCover.selected k.1 = true ∧
      canonicalCode preparedAxialViews k.1 = k.1.code ∧
      ∀ a ∈ axialSymmetries, (axialJobKey a k.1 k.2).1 = k.1 →
        twistCode k.2 ≤ twistCode (axialJobKey a k.1 k.2).2 := by
  obtain ⟨w, hw⟩ := exists_word_of_jobKey hk.toKey
  change jobKey w = k at hw
  subst k
  let k := jobKey w
  have hsmall := twistCode_lt k.2
  constructor
  · intro ⟨hselected, horder⟩
    have hmin (a : PositionPerm) (ha : a ∈ axialSymmetries) :
        jobOrder k ≤ jobOrder (axialJobKey a k.1 k.2) :=
      horder a ha ((publishedCover_selected_axial w ha).trans hselected)
    refine ⟨hselected, le_antisymm ((le_canonicalCode_iff k _).mp le_rfl).1
      ((le_canonicalCode_iff k _).mpr ⟨le_rfl, ?_⟩), ?_⟩
    · intro a ha
      change k.1.code ≤ (axialJobKey a k.1 k.2).1.code
      have h := hmin a ha
      have hbound := twistCode_lt (axialJobKey a k.1 k.2).2
      unfold jobOrder at h
      omega
    · intro a ha he
      change (axialJobKey a k.1 k.2).1 = k.1 at he
      change twistCode k.2 ≤ twistCode (axialJobKey a k.1 k.2).2
      have h := hmin a ha
      unfold jobOrder at h
      rw [he] at h
      omega
  · intro ⟨hselected, hcode, htwist⟩
    refine ⟨hselected, ?_⟩
    intro a ha _
    let v := axialJobKey a k.1 k.2
    change jobOrder k ≤ jobOrder v
    have hmin := ((le_canonicalCode_iff k k.1.code).mp hcode.ge).2 a ha
    change k.1.code ≤ v.1.code at hmin
    unfold jobOrder
    by_cases he : k.1.code = v.1.code
    · obtain ⟨u, _, hu⟩ := exists_axialWord ha w
      change jobKey u = v at hu
      have hv : ValidPackedKey v := hu ▸ validPackedKey_word u
      have h := htwist a ha (CoverKey.eq_of_code hv.2 (validPackedKey_word w).2 he.symm)
      change twistCode k.2 ≤ twistCode v.2 at h
      omega
    · omega

private def leastCornerTwists (edge : CoverKey) (b : TwistKey) : Bool :=
  (axialSymmetries.filter fun a => (axialJobKey a edge b).1 == edge).all fun a =>
    twistCode b ≤ twistCode (axialJobKey a edge b).2

private theorem leastCornerTwists_iff (edge : CoverKey) (b : TwistKey) :
    leastCornerTwists edge b = true ↔
      ∀ a ∈ axialSymmetries, (axialJobKey a edge b).1 = edge →
        twistCode b ≤ twistCode (axialJobKey a edge b).2 := by
  simp only [leastCornerTwists, List.all_eq_true, List.mem_filter, beq_iff_eq,
    decide_eq_true_eq, and_imp]

private def canonicalJobsAt (entry : CoverKey × ℕ) : List (CoverKey × TwistKey) :=
  if publishedTrits[entry.2]?.getD 48 == 48 then []
  else ((twistVectors 7).filter (leastCornerTwists entry.1)).map (entry.1, ·)

private def selectedCanonicalJobList : List (CoverKey × TwistKey) :=
  canonicalCoverEntries.flatMap canonicalJobsAt

private theorem selectedCanonicalJobList_nodup : selectedCanonicalJobList.Nodup := by
  have hkeys : canonicalCoverEntries.Pairwise (fun x y => x.1 ≠ y.1) :=
    List.pairwise_map.mp canonicalCoverEntries_keys_nodup
  apply List.nodup_flatMap.mpr
  constructor
  · intro entry _
    unfold canonicalJobsAt
    split
    · simp
    · exact ((twistVectors_nodup 7).filter _).map (fun _ _ h => congrArg Prod.snd h)
  · apply hkeys.imp
    intro a b hab k ha hb
    have hkey {entry : CoverKey × ℕ} (h : k ∈ canonicalJobsAt entry) : k.1 = entry.1 := by
      unfold canonicalJobsAt at h
      split at h
      · simp at h
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
        rfl
    exact hab ((hkey ha).symm.trans (hkey hb))

private theorem mem_canonicalJobsAt_iff (entry : CoverKey × ℕ) (key : CoverKey × TwistKey) :
    key ∈ canonicalJobsAt entry ↔
      key.1 = entry.1 ∧ (publishedTrits[entry.2]?.getD 48 != 48) = true ∧
        leastCornerTwists key.1 key.2 = true := by
  by_cases h : (publishedTrits[entry.2]?.getD 48 == 48) = true
  · simp [canonicalJobsAt, bne, h]
  · simp only [canonicalJobsAt, ite_eq_right h, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨b, ⟨_, hb⟩, rfl⟩
      have hfalse : (publishedTrits[entry.2]?.getD 48 == 48) = false :=
        Bool.eq_false_of_not_eq_true h
      exact ⟨rfl, by simp only [bne, hfalse, Bool.not_false], hb⟩
    · rintro ⟨hk, _, hb⟩
      exact ⟨key.2, ⟨mem_twistVectors _, hk ▸ hb⟩, Prod.ext hk.symm rfl⟩

private theorem selectedCanonicalJobList_toFinset :
    selectedCanonicalJobList.toFinset = selectedCanonicalJobs := by
  ext k
  rw [List.mem_toFinset, mem_selectedCanonicalJobs]
  unfold selectedCanonicalJobList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨entry, hentry, hkey⟩
    obtain ⟨hk, htrit, htwist⟩ := (mem_canonicalJobsAt_iff entry k).mp hkey
    have hmem : entry.1 ∈ canonicalCoverEntries.map Prod.fst :=
      List.mem_map.mpr ⟨entry, hentry, rfl⟩
    rw [canonicalCoverEntries_keys, List.mem_filter, decide_eq_true_eq, ← hk] at hmem
    have hvalid : ValidPackedKey k := (mem_coverKeySequence k.1).mp hmem.1
    refine ⟨hvalid, (isSelectedCanonicalJob_iff hvalid).mpr ⟨?_, hmem.2, ?_⟩⟩
    · rw [hk, publishedCover_selected_eq_trit hentry]
      exact htrit
    · exact (leastCornerTwists_iff _ _).mp htwist
  · rintro ⟨hvalid, hcanon⟩
    obtain ⟨hselected, hleast, htwist⟩ := (isSelectedCanonicalJob_iff hvalid).mp hcanon
    have hmem : k.1 ∈ canonicalCoverEntries.map Prod.fst := by
      rw [canonicalCoverEntries_keys, List.mem_filter, decide_eq_true_eq]
      exact ⟨(mem_coverKeySequence k.1).mpr hvalid, hleast⟩
    obtain ⟨entry, he, hkey⟩ := List.mem_map.mp hmem
    refine ⟨entry, he, (mem_canonicalJobsAt_iff entry k).mpr ⟨hkey.symm, ?_, ?_⟩⟩
    · rw [← hkey, publishedCover_selected_eq_trit he] at hselected
      exact hselected
    · exact (leastCornerTwists_iff _ _).mpr htwist

private def countWeightStep (weight : ℕ → ℕ) (state : ℕ × Std.HashMap ℕ ℕ) (mask : ℕ) :
    ℕ × Std.HashMap ℕ ℕ :=
  match state.2[mask]? with
  | some n => (state.1 + n, state.2)
  | none =>
    let n := weight mask
    (state.1 + n, state.2.insert mask n)

private theorem countWeightFold_eq (weight : ℕ → ℕ) (masks : List ℕ)
    (total : ℕ) (cache : Std.HashMap ℕ ℕ)
    (hcache : ∀ mask n, cache[mask]? = some n → n = weight mask) :
    (masks.foldl (countWeightStep weight) (total, cache)).1 =
      total + (masks.map weight).sum := by
  induction masks generalizing total cache with
  | nil => simp
  | cons mask masks ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    cases hget : cache[mask]? with
    | some n =>
      have hweight := hcache _ _ hget
      have hs : countWeightStep weight (total, cache) mask = (total + n, cache) := by
        simp [countWeightStep, hget]
      rw [hs, ih _ _ hcache, hweight, Nat.add_assoc]
    | none =>
      have hinsert (q n : ℕ) : (cache.insert mask (weight mask))[q]? = some n →
          n = weight q := by
        intro h
        rw [Std.HashMap.getElem?_insert] at h
        by_cases he : mask = q
        · subst q
          simpa using h.symm
        · simp [he] at h
          exact hcache q n h
      have hs : countWeightStep weight (total, cache) mask =
          (total + weight mask, cache.insert mask (weight mask)) := by
        simp [countWeightStep, hget]
      rw [hs, ih _ _ hinsert, Nat.add_assoc]

private def edgeStabilizer (edge : CoverKey) : ℕ :=
  stabilizerMask (preparedAxialViews[edge.1.toNat]?.getD []) edge

private def countedMask (entry : CoverKey × ℕ) : Option ℕ :=
  if publishedTrits[entry.2]?.getD 48 == 48 then none else some (edgeStabilizer entry.1)

private def countWeight : ℕ → ℕ :=
  countCanonicalTwists (axialSymmetries.map axialJobView)

private theorem length_flatMap_selected {E M C : Type} (skip : E → Bool) (items : E → List C)
    (mask : E → M) (weight : M → ℕ) (hlen : ∀ entry, (items entry).length = weight (mask entry))
    (entries : List E) :
    (entries.flatMap (fun e => if skip e then [] else items e)).length =
      ((entries.filterMap (fun e => if skip e then none else some (mask e))).map weight).sum := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
    rw [List.flatMap_cons, List.length_append, List.filterMap_cons, ih]
    by_cases h : skip entry = true <;> simp [h, hlen]

private theorem leastCornerTwists_length (edge : CoverKey) :
    (((twistVectors 7).filter (leastCornerTwists edge)).map (edge, ·)).length =
      countWeight (edgeStabilizer edge) := by
  rw [List.length_map]
  unfold countWeight edgeStabilizer
  rw [countCanonicalTwists_eq, List.countP_eq_length_filter]
  rfl

private theorem canonicalJobs_length (entries : List (CoverKey × ℕ)) :
    (entries.flatMap canonicalJobsAt).length =
      ((entries.filterMap countedMask).map countWeight).sum := by
  let items (entry : CoverKey × ℕ) : List (CoverKey × TwistKey) :=
    ((twistVectors 7).filter (leastCornerTwists entry.1)).map (entry.1, ·)
  have hlen (entry : CoverKey × ℕ) :
      (items entry).length = countWeight (edgeStabilizer entry.1) := by
    unfold items
    exact leastCornerTwists_length entry.1
  have h := length_flatMap_selected
    (E := CoverKey × ℕ) (C := CoverKey × TwistKey) (M := ℕ)
    (fun entry => publishedTrits[entry.2]?.getD 48 == 48)
    items (fun entry => edgeStabilizer entry.1) countWeight hlen entries
  unfold items at h
  unfold canonicalJobsAt countedMask
  exact h

private theorem canonicalJobs_count (entries : List (CoverKey × ℕ)) :
    (entries.flatMap canonicalJobsAt).length =
      ((entries.filterMap countedMask).foldl (countWeightStep countWeight) (0, ∅)).1 := by
  have hcache (mask n : ℕ) : (∅ : Std.HashMap ℕ ℕ)[mask]? = some n →
      n = countWeight mask := by simp
  have h := countWeightFold_eq countWeight (entries.filterMap countedMask) 0 ∅ hcache
  rw [zero_add] at h
  exact (canonicalJobs_length entries).trans h.symm

private theorem card_of_roster {K : Type} [DecidableEq K] (s : Finset K) (xs : List K)
    (hset : xs.toFinset = s) (hnodup : xs.Nodup) (count : ℕ) (hlen : xs.length = count) :
    s.card = count := by
  rw [← hset, List.toFinset_card_of_nodup hnodup, hlen]

private structure CanonicalJobEnumeration (entries : List (CoverKey × ℕ)) where
  jobs : Unit → List (CoverKey × TwistKey)
  count : ℕ
  jobs_eq : jobs () = entries.flatMap canonicalJobsAt
  count_eq : count = ((entries.filterMap countedMask).foldl (countWeightStep countWeight) (0, ∅)).1
  length_eq_count : (jobs ()).length = count

private def CanonicalJobEnumeration.build (entries : List (CoverKey × ℕ)) :
    CanonicalJobEnumeration entries :=
  ⟨fun _ => entries.flatMap canonicalJobsAt,
    ((entries.filterMap countedMask).foldl (countWeightStep countWeight) (0, ∅)).1,
    rfl, rfl, canonicalJobs_count entries⟩

private opaque publishedJobEnumeration : CanonicalJobEnumeration canonicalCoverEntries :=
  CanonicalJobEnumeration.build canonicalCoverEntries

private theorem publishedJobEnumeration_nodup : (publishedJobEnumeration.jobs ()).Nodup := by
  rw [publishedJobEnumeration.jobs_eq]
  exact selectedCanonicalJobList_nodup

private theorem publishedJobEnumeration_toFinset :
    (publishedJobEnumeration.jobs ()).toFinset = selectedCanonicalJobs := by
  rw [publishedJobEnumeration.jobs_eq]
  exact selectedCanonicalJobList_toFinset

private theorem card_eq_publishedJobEnumeration_count :
    selectedCanonicalJobs.card = publishedJobEnumeration.count :=
  card_of_roster selectedCanonicalJobs (publishedJobEnumeration.jobs ()) publishedJobEnumeration_toFinset
    publishedJobEnumeration_nodup publishedJobEnumeration.count publishedJobEnumeration.length_eq_count

set_option maxRecDepth 8192 in
private theorem publishedJobEnumeration_count : publishedJobEnumeration.count = 55882296 := by
  decide +native

theorem selectedCanonicalJobs_card : selectedCanonicalJobs.card = 55882296 :=
  card_eq_publishedJobEnumeration_count.trans publishedJobEnumeration_count

/-- Solving the published number of distinct selected canonical jobs is
sufficient for the diameter bound. -/
theorem diameter20_of_published_canonical_job_count (solved : Finset (CoverKey × TwistKey))
    (hkeys : solved ⊆ selectedCanonicalJobs)
    (hsolve : ∀ w : List Turn, jobKey w ∈ solved → SolvedBy 20 (eval action w))
    (hcount : 55882296 ≤ solved.card) : OuterDiameterLE 20 := by
  apply diameter20_of_selectedCanonicalJobs_card solved hkeys hsolve
  rwa [selectedCanonicalJobs_card]

end Rubik.Cube.Odd.HTM
