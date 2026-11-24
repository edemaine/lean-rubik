module

public import Rubik.OddHTMCanonicalCardinality
public import Rubik.OddHTMCompactPhase
import Mathlib.Tactic

/-! Count distinct solved canonical jobs with one bit per packed address. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace PackedCanonical

abbrev capacity : Nat := 2217093120

def compactWordKey (w : List Turn) : CoverKey × TwistKey :=
  let phase := compactPhase w
  (phase.edges, fun i => phase.corners[i.val])

theorem compactWordKey_eq (w : List Turn) : compactWordKey w = jobKey w := by
  unfold compactWordKey
  rw [compactPhase_correct]
  simp only [CompactPhase.ofWord, Vector.getElem_ofFn]
  rfl

def candidates (key : CoverKey × TwistKey) : List (CoverKey × TwistKey) :=
  (fastAxialViews.map fun view => view.key key).filter fun k => publishedCover.selected k.1

def canonicalKey (key : CoverKey × TwistKey) : Option (CoverKey × TwistKey) :=
  (candidates key).minOn? jobOrder

private theorem mem_candidates {key k : CoverKey × TwistKey} :
    k ∈ candidates key ↔
      (∃ a ∈ axialSymmetries, axialJobKey a key.1 key.2 = k) ∧
        publishedCover.selected k.1 = true := by
  simp only [candidates, fastAxialViews, List.map_map, Function.comp_def,
    FastAxialView.key_ofSymmetry, List.mem_filter, List.mem_map]

private theorem canonicalKey_spec {w : List Turn} {k : CoverKey × TwistKey}
    (h : canonicalKey (compactWordKey w) = some k) :
    ValidPackedKey k ∧ IsSelectedCanonicalJob k ∧
      ∃ a ∈ axialSymmetries, axialJobKey a (jobKey w).1 (jobKey w).2 = k := by
  rw [compactWordKey_eq] at h
  change (candidates (jobKey w)).minOn? jobOrder = some k at h
  obtain ⟨⟨a, ha, hak⟩, hselected⟩ := mem_candidates.mp (List.minOn?_mem h)
  obtain ⟨v, _, hkey⟩ := exists_axialWord ha w
  have hv : ValidPackedKey k := (hkey.trans hak) ▸ validPackedKey_word v
  refine ⟨hv, ⟨hselected, ?_⟩, a, ha, hak⟩
  intro b hb hchosen
  have hcomp : axialJobKey (a * b) (jobKey w).1 (jobKey w).2 = axialJobKey b k.1 k.2 := by
    rw [← hak]
    exact (axialJobKey_mul_word w ha hb).symm
  have hmem : axialJobKey b k.1 k.2 ∈ candidates (jobKey w) :=
    mem_candidates.mpr ⟨⟨a * b, axialSymmetries_mul ha hb, hcomp⟩, hchosen⟩
  have hleast := List.apply_minOn_le_of_mem (f := jobOrder) hmem
  rw [List.minOn_eq_of_minOn?_eq_some h] at hleast
  exact hleast

abbrev State := ByteArray × Nat

def addAddress (state : State) (address : Nat) : State :=
  if address / 8 < state.1.size ∧ marked state.1 address = false then
    (CosetBitmap.insert state.1 address, state.2 + 1)
  else state

def addWord (state : State) (w : List Turn) : State :=
  match canonicalKey (compactWordKey w) with
  | none => state
  | some k => addAddress state (packedJobAddress k)

def countWords (words : List (List Turn)) : Nat :=
  (words.foldl addWord (CosetBitmap.empty capacity, 0)).2

private def CountSpec (state : State) (addresses : Finset Nat) : Prop :=
  state.1.size = (capacity + 7) / 8 ∧
    (∀ i : Nat, marked state.1 i = true ↔ i ∈ addresses) ∧ state.2 = addresses.card

private theorem addAddress_spec {state : State} {addresses : Finset Nat} {i : Nat}
    (h : CountSpec state addresses) (hi : i / 8 < state.1.size) :
    CountSpec (addAddress state i) (Insert.insert i addresses) := by
  cases hm : marked state.1 i with
  | true =>
    have hmem := (h.2.1 i).mp hm
    simpa only [addAddress, hm, Bool.true_eq_false, and_false, ite_false,
      Finset.insert_eq_of_mem hmem] using h
  | false =>
    have hnot : i ∉ addresses := by
      intro hmem
      simpa only [hm, Bool.false_eq_true] using (h.2.1 i).mpr hmem
    rw [addAddress, ite_eq_left ⟨hi, hm⟩]
    refine ⟨?_, ?_, ?_⟩
    · change (CosetBitmap.insert state.1 i).size = _
      rw [CosetBitmap.insert, ite_eq_left hi, ByteArray.size_set!, h.1]
    · intro j
      change marked (CosetBitmap.insert state.1 i) j = true ↔ _
      rw [marked_insert, Bool.or_eq_true_iff, h.2.1 j, decide_eq_true_eq,
        Finset.mem_insert, and_iff_left hi, or_comm, eq_comm]
    · change state.2 + 1 = _
      rw [h.2.2, Finset.card_insert_of_notMem hnot]

private def roster (words : List (List Turn)) : Finset (CoverKey × TwistKey) :=
  (words.filterMap fun w => canonicalKey (compactWordKey w)).toFinset

private theorem roster_cons (w : List Turn) (words : List (List Turn)) :
    roster (w :: words) =
      match canonicalKey (compactWordKey w) with
      | none => roster words
      | some k => Insert.insert k (roster words) := by
  cases hk : canonicalKey (compactWordKey w) <;> simp [roster, hk]

private theorem keyAddress_lt {k : CoverKey × TwistKey} (hk : ValidPackedKey k) :
    packedJobAddress k < capacity := by
  have hb := hk.toKey.rank.isLt
  rwa [ValidJobKey.rank_val] at hb

private theorem fold_spec (words : List (List Turn)) (state : State) (addresses : Finset Nat)
    (h : CountSpec state addresses) :
    CountSpec (words.foldl addWord state) (addresses ∪ (roster words).image packedJobAddress) := by
  induction words generalizing state addresses with
  | nil => simpa [roster] using h
  | cons w words ih =>
    rw [List.foldl_cons, roster_cons]
    cases hk : canonicalKey (compactWordKey w) with
    | none => simpa only [addWord, hk] using ih state addresses h
    | some k =>
      have hslot : packedJobAddress k / 8 < state.1.size := by
        rw [h.1]
        have hb := keyAddress_lt (canonicalKey_spec hk).1
        unfold capacity at *
        omega
      simp only [addWord, hk, Finset.image_insert, Finset.union_insert, ← Finset.insert_union]
      exact ih _ _ (addAddress_spec h hslot)

private theorem mem_roster {words : List (List Turn)} {k : CoverKey × TwistKey}
    (hk : k ∈ roster words) : ∃ w ∈ words, canonicalKey (compactWordKey w) = some k := by
  rw [roster, List.mem_toFinset] at hk
  exact List.mem_filterMap.mp hk

private theorem roster_valid {words : List (List Turn)} {k : CoverKey × TwistKey}
    (hk : k ∈ roster words) : ValidPackedKey k := by
  obtain ⟨w, _, he⟩ := mem_roster hk
  exact (canonicalKey_spec he).1

private theorem roster_selected {words : List (List Turn)} {k : CoverKey × TwistKey}
    (hk : k ∈ roster words) : IsSelectedCanonicalJob k := by
  obtain ⟨w, _, he⟩ := mem_roster hk
  exact (canonicalKey_spec he).2.1

private theorem roster_subset (words : List (List Turn)) : roster words ⊆ selectedCanonicalJobs := by
  intro k (hk : k ∈ roster words)
  rw [mem_selectedCanonicalJobs]
  exact ⟨roster_valid hk, roster_selected hk⟩

private theorem countWords_eq (words : List (List Turn)) :
    countWords words = (roster words).card := by
  have hinit : CountSpec (CosetBitmap.empty capacity, 0) ∅ := by
    refine ⟨by simp [CosetBitmap.empty, ByteArray.size], ?_, rfl⟩
    intro i
    simp [marked_empty]
  have hcount := (fold_spec words _ _ hinit).2.2
  rw [Finset.empty_union] at hcount
  refine hcount.trans (Finset.card_image_of_injOn ?_)
  intro k hk q hq he
  exact packedJobAddress_eq_of_valid (roster_valid hk) (roster_valid hq) he

/-- Reorient each verified representative to the least selected key of its axial
orbit. The 20-turn bound follows once the packed count reaches the canonical job count. -/
theorem diameter20_of_counted_words (words : List (List Turn))
    (hsolve : ∀ v ∈ words, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hcount : 55882296 ≤ countWords words) :
    OuterDiameterLE 20 := by
  rw [countWords_eq] at hcount
  refine diameter20_of_published_canonical_job_count (roster words) (roster_subset words) ?_ hcount
  intro w hw
  obtain ⟨v, hv, hk⟩ := mem_roster hw
  obtain ⟨a, ha, hkey⟩ := (canonicalKey_spec hk).2.2
  exact solvedBy_of_axialJobKey ha hkey (hsolve v hv)

end PackedCanonical
end Rubik.Cube.Odd.HTM
