module

public import Rubik.OddHTMCanonicalCover
public meta import Rubik.OddHTMShallowCoverage
public meta import Rubik.OddHTMCompactOrbit
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! A finite list of representatives for the selected cosets reached by five turns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

namespace DepthFiveTargets

def representatives : List (List Turn) :=
  ((include_str "OddHTMDepthFiveTargets.txt").splitOn "\n").filterMap fun line =>
    if line.trimAscii.toString.isEmpty then none else decodePackedWord line.trimAscii.toString

def keys : Std.HashSet JobIndex :=
  Std.HashSet.ofList (representatives.flatMap compactOrbitKeys)

def covers (table : CoverTable) (known targets : Std.HashSet JobIndex) (p : CompactPhase) : Bool :=
  !(table.selected p.edges) || known.contains p.index || targets.contains p.index

def coverageCheck : Bool :=
  let table := publishedCover
  let known := verifiedShallowKeys
  let targets := keys
  foldCompactWords (fun valid _ p => valid && covers table known targets p)
    5 none [] (compactPhase []) true

set_option maxRecDepth 8192 in
theorem representatives_checked :
    representatives.length = 2140 ∧
      (representatives.all fun w =>
        w.length == 5 && publishedCover.selected (compactPhase w).edges &&
          !(verifiedShallowKeys.contains (compactPhase w).index)) = true ∧
      keys.size = (representatives.map fun w => (compactOrbitKeys w).eraseDups.length).sum := by
  decide +native

set_option maxRecDepth 8192 in
theorem coverage_checked : coverageCheck = true := by
  decide +native

private theorem foldl_all {A : Type} (f : A → Bool) (xs : List A) (init : Bool) :
    xs.foldl (fun a x => a && f x) init = (init && xs.all f) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, Bool.and_assoc]

private theorem covers_word (u : List Turn) (hu : u ∈ continuations 5 none)
    (hselected : publishedCover.selected (jobKey u).1 = true) :
    verifiedShallowKeys.contains (jobIndex (jobKey u)) = true ∨
      keys.contains (jobIndex (jobKey u)) = true := by
  have h := coverage_checked
  change foldCompactWords (fun valid _ p => valid && covers publishedCover verifiedShallowKeys keys p)
    5 none [] (compactPhase (List.reverse ([] : List Turn))) true = true at h
  rw [foldCompactWords_eq] at h
  simp only [List.reverse_nil, List.nil_append, foldl_all, Bool.true_and] at h
  have hc := List.all_eq_true.mp h u hu
  have hedge : (compactPhase u).edges = (jobKey u).1 := by
    rw [compactPhase_correct]
    rfl
  simp only [covers, hedge, hselected, Bool.not_true, Bool.false_or, compactPhase_index,
    Bool.or_eq_true_iff] at hc
  exact hc

/-- Any selected coset with an entry of at most five turns is in the verified
shallow table or in the orbit of a listed representative. -/
theorem of_entry (w entry : List Turn) (hlen : entry.length ≤ 5)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1)
    (hselected : publishedCover.selected (jobKey w).1 = true) :
    verifiedShallowKeys.contains (jobIndex (jobKey w)) = true ∨
      ∃ v ∈ representatives, jobIndex (jobKey w) ∈ compactOrbitKeys v := by
  have hi : (undo inverseTurn entry).length ≤ 5 := (undo_length _ _).trans_le hlen
  obtain ⟨n, hn, u, hu, heu⟩ := canonical_search_complete (undo inverseTurn entry) hi
  have hphase : phaseOne (eval action w) = phaseOne (eval action u) := by
    apply phaseOne_eq_iff.mpr
    rw [heu, eval_undo action inverseTurn inverseTurn_action, inv_inv]
    exact phaseOne_solved_iff.mp hentry
  have hk : jobKey w = jobKey u := by
    simpa only [decodeJobKey_word] using congrArg decodeJobKey hphase
  by_cases h : n ≤ 4
  · have hum : u ∈ wordsThrough 4 := List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), hu⟩
    left
    rw [hk, ← compactPhase_index]
    exact List.all_eq_true.mp verifiedShallowKeys_covers_four u hum
  have hn' : n = 5 := by omega
  subst n
  rw [hk] at hselected ⊢
  rcases covers_word u hu hselected with hknown | htarget
  · exact Or.inl hknown
  · right
    rw [keys, Std.HashSet.contains_ofList, List.contains_iff_mem] at htarget
    exact List.mem_flatMap.mp htarget

theorem solvedBy_of_entries (hsolve : ∀ v ∈ representatives, ∀ g ∈ cubeGroup,
    phaseOne g = phaseOne (eval action v) → SolvedBy 20 g)
    (w entry : List Turn) (hlen : entry.length ≤ 5)
    (hentry : phaseOne (eval action entry * eval action w) = phaseOne 1)
    (hselected : publishedCover.selected (jobKey w).1 = true) : SolvedBy 20 (eval action w) := by
  rcases of_entry w entry hlen hentry hselected with hknown | ⟨v, hv, hk⟩
  · exact solvedBy_of_verifiedShallowKeys w hknown
  · rw [compactOrbitKeys_eq] at hk
    exact solvedBy_of_fastAxialOrbitKeys hk (hsolve v hv)

end DepthFiveTargets
end Rubik.Cube.Odd.HTM
