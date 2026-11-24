module

public import Rubik.OddHTMTranslatedCosets
public import Rubik.OddHTMPhaseDecode
public import Rubik.OddHTMCompactPhase
import Std.Data.HashMap
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Group short words by phase-one key once to obtain multiple entries
for a coset. Each proposed entry is checked against the representative. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def verifiedEntryHits (p : cubeGroup) (depth : Nat) (entries : List (List Turn)) :
    List preservedPhase :=
  entries.foldl (markResidual (fun xs g => g :: xs) p depth) []

theorem verifiedEntryHits_sound (p : cubeGroup) (depth : Nat) (entries : List (List Turn)) :
    ∀ g ∈ verifiedEntryHits p depth entries, CosetHit p.val depth g.val := by
  let valid (xs : List preservedPhase) := ∀ g ∈ xs, CosetHit p.val depth g.val
  unfold verifiedEntryHits
  apply List.foldlRecOn (motive := valid)
  · intro g hg
    simp at hg
  · intro xs hx w _
    apply markResidual_sound (fun xs g => g :: xs) valid (p := p) (k := depth) _ hx w
    intro ys b hy hb a ha
    rcases List.mem_cons.mp ha with rfl | hm
    · exact hb
    · exact hy _ hm

def checkEntryTranslations (exceptions : List DensePhaseTwo) (depth : Nat)
    (word : List Turn) (entries : List (List Turn)) : Bool :=
  checkTranslatedBalls exceptions (verifiedEntryHits (wordPosition word) depth entries)

theorem checkEntryTranslations_sound {exceptions : List DensePhaseTwo} {radius depth : Nat}
    {word : List Turn} {entries : List (List Turn)}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (hcheck : checkEntryTranslations exceptions depth word entries = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action word)) :
    SolvedBy (depth + radius) g := by
  apply solvedBy_of_coset_coverage (wordPosition word) _ hg hphase
  exact checkTranslatedBalls_sound hball (verifiedEntryHits_sound _ _ _) hcheck

def wordsThrough (depth : Nat) : List (List Turn) :=
  (List.range (depth + 1)).flatMap fun n => continuations n none

def insertShallowWord (acc : Std.HashMap JobIndex (List (List Turn)))
    (w : List Turn) (p : CompactPhase) : Std.HashMap JobIndex (List (List Turn)) :=
  let key := p.index
  acc.insert key (w :: (acc[key]?.getD []))

def shallowWordBuckets (depth : Nat) : List (List (List Turn)) :=
  let index := (depth + 1).fold
    (fun n _ acc => foldCompactWords insertShallowWord n none [] (compactPhase []) acc) {}
  index.toList.map Prod.snd

theorem shallowWordBuckets_eq (depth : Nat) :
    shallowWordBuckets depth =
      ((wordsThrough depth).foldl (fun acc w => insertShallowWord acc w (compactPhase w))
        {}).toList.map Prod.snd := by
  have h (n : Nat) :
      n.fold (fun i _ acc => foldCompactWords insertShallowWord i none [] (compactPhase []) acc) {} =
        ((List.range n).flatMap fun i => continuations i none).foldl
          (fun acc w => insertShallowWord acc w (compactPhase w)) {} := by
    induction n with
    | zero => simp only [Nat.fold_zero, List.range_zero, List.flatMap_nil, List.foldl_nil]
    | succ n ih =>
      simp only [Nat.fold_succ, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.foldl_append]
      rw [ih]
      simpa only [List.reverse_nil, List.nil_append] using
        foldCompactWords_eq insertShallowWord n none []
          (((List.range n).flatMap fun i => continuations i none).foldl
            (fun acc w => insertShallowWord acc w (compactPhase w)) {})
  exact congrArg (fun table => table.toList.map Prod.snd) (h (depth + 1))

def checkWordBucket (exceptions : List DensePhaseTwo) (depth : Nat) (bucket : List (List Turn)) :
    Option (List Turn) :=
  match bucket with
  | [] => none
  | w :: _ =>
    if checkEntryTranslations exceptions depth w (bucket.map (undo inverseTurn)) then some w
    else none

theorem checkWordBucket_sound {exceptions : List DensePhaseTwo} {radius depth : Nat}
    {bucket : List (List Turn)} {word : List Turn}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (hcheck : checkWordBucket exceptions depth bucket = some word)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action word)) :
    SolvedBy (depth + radius) g := by
  cases bucket with
  | nil => contradiction
  | cons w rest =>
    simp only [checkWordBucket] at hcheck
    split at hcheck
    · rename_i hyes
      have he := Option.some.inj hcheck
      subst word
      exact checkEntryTranslations_sound hball hyes hg hphase
    · contradiction

def shallowTranslatedKeys (exceptions : List DensePhaseTwo) (depth : Nat) : Std.HashSet JobIndex :=
  let checked := (shallowWordBuckets depth).filterMap (checkWordBucket exceptions depth)
  Std.HashSet.ofList (checked.map fun w => jobIndex (jobKey w))

def checkShallowTranslatedCoset (exceptions : List DensePhaseTwo) (depth : Nat)
    (key : PhaseKey) : Bool :=
  (shallowTranslatedKeys exceptions depth).contains (jobIndex (decodeJobKey key))

theorem checkShallowTranslatedCoset_sound {exceptions : List DensePhaseTwo} {radius depth : Nat}
    (hball : checkPhaseTwoExcept radius exceptions = true) (w : List Turn)
    (hcheck : checkShallowTranslatedCoset exceptions depth (phaseOne (eval action w)) = true) :
    SolvedBy (depth + radius) (eval action w) := by
  rw [checkShallowTranslatedCoset, shallowTranslatedKeys, decodeJobKey_word,
    Std.HashSet.contains_ofList, List.contains_iff_mem] at hcheck
  obtain ⟨v, hv, hk⟩ := List.mem_map.mp hcheck
  obtain ⟨bucket, _, hbucket⟩ := List.mem_filterMap.mp hv
  exact checkWordBucket_sound hball hbucket (word_mem_cubeGroup w)
    (phaseOne_of_jobKey_eq (jobIndex_injective hk.symm))

end Rubik.Cube.Odd.HTM
