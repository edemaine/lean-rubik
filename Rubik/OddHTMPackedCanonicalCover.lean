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

def selected (k : CoverKey × TwistKey) : Bool :=
  (publishedCover.selected k.1 && decide (canonicalCode preparedAxialViews k.1 = k.1.code)) &&
    fastAxialViews.all fun view =>
      let v := view.key k
      if v.1 == k.1 then decide (twistCode k.2 ≤ twistCode v.2) else true

theorem selected_iff {k : CoverKey × TwistKey} (hk : ValidPackedKey k) :
    selected k = true ↔ IsSelectedCanonicalJob k := by
  rw [isSelectedCanonicalJob_iff hk]
  simp only [selected, Bool.and_eq_true_iff, decide_eq_true_eq, fastAxialViews, List.all_map,
    Function.comp_def, FastAxialView.key_ofSymmetry, List.all_eq_true]
  constructor
  · rintro ⟨⟨hsel, hcode⟩, hall⟩
    refine ⟨hsel, hcode, fun a ha he => ?_⟩
    simpa only [he, beq_self_eq_true, ite_true, decide_eq_true_eq] using hall a ha
  · rintro ⟨hsel, hcode, hall⟩
    refine ⟨⟨hsel, hcode⟩, fun a ha => ?_⟩
    split
    · rename_i he
      exact decide_eq_true (hall a ha (beq_iff_eq.mp he))
    · rfl

abbrev State := ByteArray × Nat

def addAddress (state : State) (address : Nat) : State :=
  if address / 8 < state.1.size ∧ marked state.1 address = false then
    (CosetBitmap.insert state.1 address, state.2 + 1)
  else state

def addWord (state : State) (w : List Turn) : State :=
  let k := compactWordKey w
  if selected k then addAddress state (packedJobAddress k) else state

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
  ((words.filter fun w => selected (compactWordKey w)).map jobKey).toFinset

private theorem roster_cons (w : List Turn) (words : List (List Turn)) :
    roster (w :: words) =
      if selected (compactWordKey w) then Insert.insert (jobKey w) (roster words) else roster words := by
  simp only [roster, List.filter_cons]
  split <;> simp

private theorem wordAddress_lt (w : List Turn) : packedJobAddress (jobKey w) < capacity := by
  let k := (validPackedKey_word w).toKey
  have hb := k.rank.isLt
  rw [ValidJobKey.rank_val] at hb
  exact hb

private theorem fold_spec (words : List (List Turn)) (state : State) (addresses : Finset Nat)
    (h : CountSpec state addresses) :
    CountSpec (words.foldl addWord state) (addresses ∪ (roster words).image packedJobAddress) := by
  induction words generalizing state addresses with
  | nil => simpa [roster] using h
  | cons w words ih =>
    rw [List.foldl_cons, roster_cons]
    by_cases hs : selected (compactWordKey w) = true
    · have hslot : packedJobAddress (jobKey w) / 8 < state.1.size := by
        rw [h.1]
        have hb := wordAddress_lt w
        unfold capacity at *
        omega
      have hstep : addWord state w = addAddress state (packedJobAddress (jobKey w)) := by
        unfold addWord
        rw [ite_eq_left hs, compactWordKey_eq]
      rw [hstep, ite_eq_left hs, Finset.image_insert, Finset.union_insert]
      rw [← Finset.insert_union]
      exact ih _ _ (addAddress_spec h hslot)
    · have hstep : addWord state w = state := by
        unfold addWord
        rw [ite_eq_right hs]
      rw [hstep, ite_eq_right hs]
      exact ih _ _ h

private theorem mem_roster {words : List (List Turn)} {k : CoverKey × TwistKey}
    (hk : k ∈ roster words) :
    ∃ w ∈ words, selected (compactWordKey w) = true ∧ jobKey w = k := by
  rw [roster, List.mem_toFinset] at hk
  obtain ⟨w, hw, hkey⟩ := List.mem_map.mp hk
  exact ⟨w, (List.mem_filter.mp hw).1, (List.mem_filter.mp hw).2, hkey⟩

private theorem roster_valid {words : List (List Turn)} {k : CoverKey × TwistKey}
    (hk : k ∈ roster words) : ValidPackedKey k := by
  obtain ⟨w, _, _, he⟩ := mem_roster hk
  exact he ▸ validPackedKey_word w

private theorem roster_selected {words : List (List Turn)} {k : CoverKey × TwistKey}
    (hk : k ∈ roster words) : IsSelectedCanonicalJob k := by
  obtain ⟨w, _, hs, he⟩ := mem_roster hk
  have hc : selected (jobKey w) = true := (compactWordKey_eq w) ▸ hs
  exact he ▸ (selected_iff (validPackedKey_word w)).mp hc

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

/-- Distinct selected canonical addresses of verified representatives suffice
once their packed count reaches the exact size of the canonical job set. -/
theorem diameter20_of_counted_words (words : List (List Turn))
    (hsolve : ∀ v ∈ words, ∀ g ∈ cubeGroup,
      phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (hcount : 55882296 ≤ countWords words) :
    OuterDiameterLE 20 := by
  rw [countWords_eq] at hcount
  refine diameter20_of_published_canonical_job_count (roster words) (roster_subset words) ?_ hcount
  intro w hw
  obtain ⟨v, hv, _, hk⟩ := mem_roster hw
  exact hsolve v hv (eval action w) (wordPosition w).property (phaseOne_of_jobKey_eq hk).symm

end PackedCanonical
end Rubik.Cube.Odd.HTM
