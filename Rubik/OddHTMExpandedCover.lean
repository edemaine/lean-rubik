module

public import Rubik.OddHTMCanonicalSelection
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! Verify the alias and trit lookups of the published edge-cover table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def coverKeySequence : List CoverKey :=
  flipMasks.flatMap fun f => middleMasks.map fun m => (m, f)

theorem mem_coverKeySequence (k : CoverKey) :
    k ∈ coverKeySequence ↔ k.1 ∈ middleMasks ∧ k.2 ∈ flipMasks := by
  rcases k with ⟨m, f⟩
  simp [coverKeySequence, and_comm]

theorem coverKeySequence_nodup : coverKeySequence.Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => middleMasks_nodup.map (fun _ _ h => congrArg Prod.fst h), ?_⟩
  exact flipMasks_nodup.imp fun {a b} hab key ha hb => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n, _, he⟩ := List.mem_map.mp hb
    exact hab (congrArg Prod.snd he).symm

def canonicalCoverEntries : List (CoverKey × ℕ) :=
  (coverKeySequence.filter fun k => canonicalCode preparedAxialViews k = k.code).zipIdx

theorem canonicalCoverEntries_keys :
    canonicalCoverEntries.map Prod.fst =
      coverKeySequence.filter (fun k => canonicalCode preparedAxialViews k = k.code) := by
  rw [canonicalCoverEntries, List.zipIdx_map_fst]

theorem canonicalCoverEntries_keys_nodup : (canonicalCoverEntries.map Prod.fst).Nodup := by
  rw [canonicalCoverEntries_keys]
  exact coverKeySequence_nodup.filter _

private theorem foldKeys_eq {A : Type} (f : A → CoverKey → A) (init : A) :
    foldKeys f init = coverKeySequence.foldl f init := by
  simp only [foldKeys, coverKeySequence, List.foldl_flatMap, List.foldl_map]

private theorem code_eq_of_valid {k q : CoverKey} (hk : k ∈ coverKeySequence)
    (hq : q ∈ coverKeySequence) (he : k.code = q.code) : k = q :=
  CoverKey.code_inj ((mem_coverKeySequence k).mp hk).2 ((mem_coverKeySequence q).mp hq).2 he

private theorem foldl_lookup_eq {K S V : Type} [DecidableEq K]
    (keys : List K) (write : S → K → S) (read : S → V) (good : S → Prop)
    (target : K) (value : V) (initial : S) (hi : good initial)
    (hwrite : ∀ k ∈ keys, ∀ s, good s → good (write s k) ∧
      read (write s k) = if k = target then value else read s) :
    read (keys.foldl write initial) = if target ∈ keys then value else read initial := by
  induction keys generalizing initial with
  | nil => simp
  | cons k keys ih =>
    obtain ⟨hg, he⟩ := hwrite k List.mem_cons_self initial hi
    rw [List.foldl_cons, ih (write initial k) hg
      (fun l hl => hwrite l (List.mem_cons_of_mem _ hl)), he]
    by_cases hk : k = target <;> simp [hk, Ne.symm, List.mem_cons]

private theorem arrayGetD_eq_getElem! (data : Array Nat) (i : Nat) :
    data[i]?.getD 0 = data[i]! := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  rfl

private theorem byteGetD_eq_getElem! (data : ByteArray) (i : Nat) :
    data[i]?.getD 0 = data[i]! := by
  by_cases hi : i < data.size
  · rw [getElem?_pos data i hi, Option.getD_some, getElem!_pos data i hi]
  · rw [getElem?_neg data i hi, Option.getD_none, getElem!_neg data i hi]
    rfl

private theorem records_alias (data : ByteArray) (key : CoverKey) (hk : key ∈ coverKeySequence) :
    (foldKeys (recordCoverKey data preparedAxialViews) coverRecordsInitial).2.2[key.code]?.getD 0 =
      canonicalCode preparedAxialViews key := by
  rw [foldKeys_eq]
  rw [foldl_lookup_eq coverKeySequence (recordCoverKey data preparedAxialViews)
    (fun r => r.2.2[key.code]?.getD 0) (fun r => r.2.2.size = keyCapacity)
    key (canonicalCode preparedAxialViews key) coverRecordsInitial (by simp [coverRecordsInitial]) ?_,
    ite_eq_left hk]
  intro k hmem state hs
  obtain ⟨flags, cursor, aliases⟩ := state
  simp only [recordCoverKey]
  have hb : k.code < aliases.size := by rw [hs]; exact code_lt k
  have ha : ((aliases.set! k.code (canonicalCode preparedAxialViews k))[key.code]?.getD 0) =
      if k = key then canonicalCode preparedAxialViews key else aliases[key.code]?.getD 0 := by
    rw [arrayGetD_eq_getElem!, arrayGetD_eq_getElem! aliases]
    by_cases he : k = key
    · subst k
      rw [ite_eq_left rfl, Array.getElem!_set!_self _ _ _ hb]
    · have hn : k.code ≠ key.code := fun heq => he (code_eq_of_valid hmem hk heq)
      rw [ite_eq_right he, Array.getElem!_set!_ne _ _ _ _ hn]
  split <;> simp_all only [Array.size_set!, and_self]

private theorem written_flag (rows : CoverRecords) (key : CoverKey) (hk : key ∈ coverKeySequence) :
    (foldKeys (writeCoverFlag rows) (ByteArray.mk (Array.replicate keyCapacity 0)))[key.code]?.getD 0 =
      rows.1[rows.2.2[key.code]?.getD 0]?.getD 0 := by
  rw [foldKeys_eq]
  rw [foldl_lookup_eq coverKeySequence (writeCoverFlag rows)
    (fun r => r[key.code]?.getD 0) (fun r : ByteArray => r.size = keyCapacity)
    key (rows.1[rows.2.2[key.code]?.getD 0]?.getD 0) (ByteArray.mk (Array.replicate keyCapacity 0))
    (by simp [ByteArray.size]) ?_, ite_eq_left hk]
  intro k hmem flags hs
  refine ⟨by simpa only [writeCoverFlag, ByteArray.size_set!] using hs, ?_⟩
  rw [writeCoverFlag, byteGetD_eq_getElem!, byteGetD_eq_getElem! flags]
  by_cases he : k = key
  · subst k
    rw [ite_eq_left rfl, ByteArray.getElem!_set!_self _ _ _ (hs ▸ code_lt key)]
  · have hn : k.code ≠ key.code := fun heq => he (code_eq_of_valid hmem hk heq)
    rw [ite_eq_right he, ByteArray.getElem!_set!_ne _ _ _ _ hn]

private theorem expandCover_flag (data : ByteArray) (key : CoverKey) (hk : key ∈ coverKeySequence) :
    (expandCover data).flags[key.code]?.getD 0 =
      (foldKeys (recordCoverKey data preparedAxialViews) coverRecordsInitial).1[
        canonicalCode preparedAxialViews key]?.getD 0 := by
  rw [expandCover, written_flag _ _ hk, records_alias data key hk]

theorem publishedCover_selected_eq_of_code {k q : CoverKey}
    (hk : k ∈ coverKeySequence) (hq : q ∈ coverKeySequence)
    (he : canonicalCode preparedAxialViews k = canonicalCode preparedAxialViews q) :
    publishedCover.selected k = publishedCover.selected q := by
  rw [CoverTable.selected, CoverTable.selected, publishedCover,
    expandCover_flag publishedTrits k hk, expandCover_flag publishedTrits q hq, he]

theorem publishedCover_selected_axial (w : List Turn) {a : PositionPerm}
    (ha : a ∈ axialSymmetries) :
    publishedCover.selected (axialJobKey a (jobKey w).1 (jobKey w).2).1 =
      publishedCover.selected (jobKey w).1 := by
  obtain ⟨v, _, hk⟩ := exists_axialWord ha w
  refine publishedCover_selected_eq_of_code ((mem_coverKeySequence _).mpr ?_) ?_
    (canonicalCode_axial w ha)
  · rw [← hk]
    exact validPackedKey_word v
  · exact (mem_coverKeySequence _).mpr (validPackedKey_word w)

private theorem record_flags_size (data : ByteArray) (s : CoverRecords) (k : CoverKey) :
    (recordCoverKey data preparedAxialViews s k).1.size = s.1.size := by
  obtain ⟨flags, cursor, aliases⟩ := s
  simp only [recordCoverKey]
  split <;> simp

private theorem record_flag_ne (data : ByteArray) (s : CoverRecords) (k q : CoverKey)
    (h : k.code ≠ q.code) :
    (recordCoverKey data preparedAxialViews s k).1[q.code]?.getD 0 = s.1[q.code]?.getD 0 := by
  obtain ⟨flags, cursor, aliases⟩ := s
  simp only [recordCoverKey]
  split
  · rename_i hc
    simp only [byteGetD_eq_getElem!]
    rw [← hc, ByteArray.getElem!_set!_ne _ _ _ _ h]
  · rfl

private theorem records_keep_flag (data : ByteArray) (keys : List CoverKey)
    (hkeys : ∀ k ∈ keys, k ∈ coverKeySequence) (s : CoverRecords)
    (hs : s.1.size = keyCapacity) (q : CoverKey) (hq : q ∈ coverKeySequence)
    (hn : q ∉ keys) :
    (keys.foldl (recordCoverKey data preparedAxialViews) s).1[q.code]?.getD 0 = s.1[q.code]?.getD 0 := by
  rw [foldl_lookup_eq keys (recordCoverKey data preparedAxialViews)
    (fun r => r.1[q.code]?.getD 0) (fun r => r.1.size = keyCapacity) q 0 s hs ?_, ite_eq_right hn]
  intro k hk r hr
  have hne : k ≠ q := fun he => hn (he ▸ hk)
  have hcode : k.code ≠ q.code := fun heq => hne (code_eq_of_valid (hkeys k hk) hq heq)
  exact ⟨(record_flags_size data r k).trans hr, (record_flag_ne data r k q hcode).trans (ite_eq_right hne).symm⟩

private theorem records_trit (data : ByteArray) (keys : List CoverKey)
    (hkeys : ∀ k ∈ keys, k ∈ coverKeySequence) (hnodup : keys.Nodup) (s : CoverRecords)
    (hs : s.1.size = keyCapacity) (q : CoverKey) (i : Nat)
    (hq : (q, i) ∈ (keys.filter (fun k => canonicalCode preparedAxialViews k = k.code)).zipIdx s.2.1) :
    (keys.foldl (recordCoverKey data preparedAxialViews) s).1[q.code]?.getD 0 =
      data[i]?.getD 48 - 48 := by
  induction keys generalizing s with
  | nil => simp at hq
  | cons k keys ih =>
    have hrest (a : CoverKey) (ha : a ∈ keys) := hkeys a (List.mem_cons_of_mem _ ha)
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hnodup
    let next := recordCoverKey data preparedAxialViews s k
    have hsize := (record_flags_size data s k).trans hs
    rw [List.foldl_cons]
    by_cases hc : k.code = canonicalCode preparedAxialViews k
    · have hr : decide (canonicalCode preparedAxialViews k = k.code) = true := decide_eq_true hc.symm
      have hcursor : next.2.1 = s.2.1 + 1 := by
        obtain ⟨flags, cursor, aliases⟩ := s
        simp [next, recordCoverKey, hc]
      simp only [List.filter_cons, hr, ite_true, List.zipIdx_cons] at hq
      rcases List.mem_cons.mp hq with h | h
      · obtain ⟨hkey, hindex⟩ := Prod.mk.inj h
        subst q i
        rw [records_keep_flag data keys hrest next hsize k (hkeys k List.mem_cons_self) hn]
        obtain ⟨flags, cursor, aliases⟩ := s
        have hb : k.code < flags.size := by rw [hs]; exact code_lt k
        simp only [next, recordCoverKey, hc, ite_true]
        rw [byteGetD_eq_getElem!, ← hc, ByteArray.getElem!_set!_self _ _ _ hb]
      · exact ih hrest hnd next hsize (hcursor ▸ h)
    · have hr : decide (canonicalCode preparedAxialViews k = k.code) = false := by
        exact decide_eq_false (Ne.symm hc)
      have hcursor : next.2.1 = s.2.1 := by
        obtain ⟨flags, cursor, aliases⟩ := s
        simp [next, recordCoverKey, hc]
      simp only [List.filter_cons, hr, Bool.false_eq_true, ite_false] at hq
      exact ih hrest hnd next hsize (hcursor ▸ hq)

private theorem sub_48_nonzero (a : UInt8) : (a - 48 != 0) = (a != 48) := by
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← UInt8.toNat_inj, UInt8.toNat_sub]
  have ha := a.toNat_lt
  change (208 + a.toNat) % 256 = 0 ↔ a.toNat = 48
  omega

theorem publishedCover_selected_eq_trit {k : CoverKey} {i : ℕ}
    (h : (k, i) ∈ canonicalCoverEntries) :
    publishedCover.selected k = (publishedTrits[i]?.getD 48 != 48) := by
  have hk : k ∈ canonicalCoverEntries.map Prod.fst :=
    List.mem_map.mpr ⟨(k, i), h, rfl⟩
  simp only [canonicalCoverEntries_keys, List.mem_filter, decide_eq_true_eq] at hk
  have hc' := hk.2
  have he : (k, i) ∈ (coverKeySequence.filter (fun k => canonicalCode preparedAxialViews k = k.code)).zipIdx coverRecordsInitial.2.1 := by
    have hi : coverRecordsInitial.2.1 = 0 := rfl
    rw [hi]
    simpa only [canonicalCoverEntries] using h
  have htrit := records_trit publishedTrits coverKeySequence (fun k hk => hk)
    coverKeySequence_nodup coverRecordsInitial (by simp [coverRecordsInitial, ByteArray.size]) k i he
  rw [CoverTable.selected, publishedCover, expandCover_flag _ _ hk.1, hc', foldKeys_eq, htrit, sub_48_nonzero]

end Rubik.Cube.Odd.HTM
