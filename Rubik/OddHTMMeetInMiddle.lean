module

public import Rubik.OddHTMShallowJobs
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic

/-! Split a bounded entry search into two word searches. The prefix
table is shared across target cosets, and each backward suffix asks for
only one prefix key. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def prefixWordTable (words : List (List Turn)) : Std.HashMap JobIndex (List (List Turn)) :=
  words.foldl (fun acc w => insertShallowWord acc w (compactPhase w)) {}

theorem prefixWordTable_mem (words : List (List Turn)) (key : JobIndex) (word : List Turn) :
    word ∈ ((prefixWordTable words)[key]?.getD []) ↔
      word ∈ words ∧ (compactPhase word).index = key := by
  induction words using List.reverseRecOn with
  | nil => simp [prefixWordTable]
  | append_singleton ws w ih =>
    simp only [prefixWordTable, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change word ∈ (insertShallowWord (prefixWordTable ws) w (compactPhase w))[key]?.getD [] ↔ _
    rw [insertShallowWord, Std.HashMap.getElem?_insert]
    simp only [beq_iff_eq, List.mem_append, List.mem_singleton]
    by_cases hkey : (compactPhase w).index = key
    · simp only [hkey, ite_true, Option.getD_some, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hw, h⟩)
        · exact ⟨Or.inr rfl, hkey⟩
        · exact ⟨Or.inl hw, h⟩
      · rintro ⟨hw | rfl, h⟩
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl rfl
    · simp only [hkey, ite_false, ih]
      constructor
      · exact fun ⟨hw, h⟩ => ⟨Or.inl hw, h⟩
      · rintro ⟨hw | rfl, h⟩
        · exact ⟨hw, h⟩
        · exact (hkey h).elim

theorem phaseOne_append_undo_eq_iff (front backward target : List Turn) :
    phaseOne (eval action (front ++ undo inverseTurn backward)) = phaseOne (eval action target) ↔
      phaseOne (eval action front) = phaseOne (eval action (target ++ backward)) := by
  rw [eval_append, eval_append, eval_undo action inverseTurn inverseTurn_action,
    phaseOne_eq_iff, phaseOne_eq_iff, mul_inv_rev, mul_assoc]

/-- Reuse the forward table for queries from multiple target cosets. -/
def meetWordsFrom (table : Std.HashMap JobIndex (List (List Turn)))
    (target : List Turn) (suffixDepth : Nat) : List (List Turn) :=
  (wordsThrough suffixDepth).flatMap fun backward =>
    let key := (compactPhase (target ++ backward)).index
    (table[key]?.getD []).map fun front => front ++ undo inverseTurn backward

/-- Return words in the target coset with an uneven split of the length budget. -/
def meetWords (target : List Turn) (prefixDepth suffixDepth : Nat) : List (List Turn) :=
  meetWordsFrom (prefixWordTable (wordsThrough prefixDepth)) target suffixDepth

private theorem length_le_of_mem_wordsThrough {word : List Turn} {depth : Nat}
    (h : word ∈ wordsThrough depth) : word.length ≤ depth := by
  obtain ⟨n, hn, hw⟩ := List.mem_flatMap.mp h
  rw [(mem_continuations n none word).mp hw |>.1]
  exact Nat.lt_succ_iff.mp (List.mem_range.mp hn)

theorem meetWords_sound {target word : List Turn} {prefixDepth suffixDepth : Nat}
    (h : word ∈ meetWords target prefixDepth suffixDepth) :
    word.length ≤ prefixDepth + suffixDepth ∧
      phaseOne (eval action word) = phaseOne (eval action target) := by
  obtain ⟨backward, hb, ht⟩ := List.mem_flatMap.mp h
  obtain ⟨front, hp, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp, hk⟩ := (prefixWordTable_mem _ _ _).mp hp
  refine ⟨by
    rw [List.length_append, undo_length]
    exact Nat.add_le_add (length_le_of_mem_wordsThrough hp) (length_le_of_mem_wordsThrough hb), ?_⟩
  apply (phaseOne_append_undo_eq_iff _ _ _).mpr
  simp only [compactPhase_index] at hk
  exact phaseOne_of_jobKey_eq (jobIndex_injective hk)

theorem meetWords_complete (target word : List Turn) {prefixDepth suffixDepth : Nat}
    (hlen : word.length ≤ prefixDepth + suffixDepth)
    (hphase : phaseOne (eval action word) = phaseOne (eval action target)) :
    ∃ v ∈ meetWords target prefixDepth suffixDepth, eval action v = eval action word := by
  let left := word.take prefixDepth
  let right := word.drop prefixDepth
  have hl : left.length ≤ prefixDepth := by simp [left]
  have hr : (undo inverseTurn right).length ≤ suffixDepth := by
    rw [undo_length, List.length_drop]
    omega
  obtain ⟨n, hn, front, hp, hep⟩ := canonical_search_complete left hl
  obtain ⟨m, hm, backward, hb, heb⟩ := canonical_search_complete (undo inverseTurn right) hr
  have hp' : front ∈ wordsThrough prefixDepth :=
    List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), hp⟩
  have hb' : backward ∈ wordsThrough suffixDepth :=
    List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (by omega), hb⟩
  let joined := front ++ undo inverseTurn backward
  have hjoin : eval action joined = eval action word := by
    change eval action (front ++ undo inverseTurn backward) = _
    rw [eval_append, eval_undo action inverseTurn inverseTurn_action, heb,
      eval_undo action inverseTurn inverseTurn_action, inv_inv, hep, ← eval_append]
    change eval action (word.take prefixDepth ++ word.drop prefixDepth) = _
    rw [List.take_append_drop]
  have hkey : (compactPhase front).index = (compactPhase (target ++ backward)).index := by
    have hh : phaseOne (eval action joined) = phaseOne (eval action target) := by rwa [hjoin]
    have hm' := (phaseOne_append_undo_eq_iff front backward target).mp hh
    have hk := congrArg decodeJobKey hm'
    simp only [decodeJobKey_word] at hk
    simp only [compactPhase_index, hk]
  have hgroup := (prefixWordTable_mem (wordsThrough prefixDepth) _ front).mpr ⟨hp', hkey⟩
  exact ⟨joined, List.mem_flatMap.mpr ⟨backward, hb', List.mem_map.mpr ⟨front, hgroup, rfl⟩⟩, hjoin⟩

def checkMeetTranslatedCoset (exceptions : List DensePhaseTwo) (word : List Turn)
    (prefixDepth suffixDepth : Nat) : Bool :=
  checkEntryTranslations exceptions (prefixDepth + suffixDepth) word
    ((meetWords word prefixDepth suffixDepth).map (undo inverseTurn))

theorem checkMeetTranslatedCoset_sound {exceptions : List DensePhaseTwo} {radius prefixDepth suffixDepth : Nat}
    {word : List Turn} (hball : CosetBitmap.checkPhaseTwoExcept radius exceptions = true)
    (hcheck : checkMeetTranslatedCoset exceptions word prefixDepth suffixDepth = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action word)) :
    SolvedBy (prefixDepth + suffixDepth + radius) g :=
  checkEntryTranslations_sound hball hcheck hg hphase

end Rubik.Cube.Odd.HTM
