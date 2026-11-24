module

public import Rubik.OddHTMShallowJobs
import Std.Data.HashSet.Lemmas
import Mathlib.Tactic

/-! Cosets can share a certificate when their alternate entry paths differ
by the same translation of the phase-two ball. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def translationClears (exceptions : List DensePhaseTwo) (shift : preservedPhase) : Bool :=
  let excluded := Std.HashSet.ofList exceptions
  let step := cachedDenseStep (TranslationRanks.ofRows exceptions) shift
  exceptions.all fun q => !(excluded.contains (step.apply q))

theorem translationClears_sound {exceptions : List DensePhaseTwo} {radius depth : Nat}
    {p : PositionPerm} {a b : preservedPhase}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (ha : CosetHit p depth a.val) (hb : CosetHit p depth b.val)
    (hclear : translationClears exceptions (b * a⁻¹) = true)
    (g : preservedPhase) : CosetHit p (depth + radius) g.val := by
  apply checkTranslatedBalls_sound (hits := [a, b]) hball _ _ g
  · intro hit hh
    rcases (by simpa using hh : hit = a ∨ hit = b) with rfl | rfl
    · exact ha
    · exact hb
  · simpa only [checkTranslatedBalls, checkTranslatedBallsWith, List.map_cons, List.map_nil,
      List.any_cons, List.any_nil, Bool.or_false, translationClears] using hclear

def entryShift (base other : List Turn) : Option preservedPhase :=
  let p := wordPosition base
  let q := wordPosition other
  if h : (compactPhase base).index = (compactPhase other).index then
    some ⟨(q⁻¹ * p).val, (q⁻¹ * p).property, phaseOne_eq_iff.mp
      (phaseOne_of_jobKey_eq (jobIndex_injective (by simpa only [compactPhase_index] using h)))⟩
  else none

theorem entryShift_value {base other : List Turn} {shift : preservedPhase}
    (h : entryShift base other = some shift) :
    shift.val = (eval action other)⁻¹ * eval action base := by
  unfold entryShift at h
  dsimp only at h
  split at h
  · exact (congrArg Subtype.val (Option.some.inj h)).symm
  · contradiction

def verifiedShiftKeys (exceptions : List DensePhaseTwo) (examples : List (List Turn × List Turn)) :
    Std.HashSet DensePhaseTwo :=
  let shifts := examples.filterMap fun (base, other) => entryShift base other
  Std.HashSet.ofList ((shifts.filter (translationClears exceptions)).map rowCoords)

theorem verifiedShiftKeys_sound (exceptions : List DensePhaseTwo) (examples : List (List Turn × List Turn))
    (shift : preservedPhase) (h : (verifiedShiftKeys exceptions examples).contains (rowCoords shift) = true) :
    translationClears exceptions shift = true := by
  rw [verifiedShiftKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at h
  obtain ⟨cert, hc, he⟩ := List.mem_map.mp h
  have hinj : Function.Injective rowCoords := densePhaseTwo.injective.comp phaseCoordinates_bijective.1
  exact hinj he ▸ (List.mem_filter.mp hc).2

def checkShiftBucket (keys : Std.HashSet DensePhaseTwo) (depth : Nat) (bucket : List (List Turn)) :
    Option (List Turn) :=
  match bucket with
  | [] => none
  | base :: others =>
    if base.length ≤ depth && others.any (fun other => other.length ≤ depth &&
      (entryShift base other).any (fun shift => keys.contains (rowCoords shift)))
    then some base
    else none

theorem checkShiftBucket_sound {exceptions : List DensePhaseTwo}
    {examples : List (List Turn × List Turn)} {radius depth : Nat} {bucket : List (List Turn)}
    {w : List Turn} (hball : checkPhaseTwoExcept radius exceptions = true)
    (hcheck : checkShiftBucket (verifiedShiftKeys exceptions examples) depth bucket = some w)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action w)) :
    SolvedBy (depth + radius) g := by
  cases bucket with
  | nil => contradiction
  | cons base others =>
    simp only [checkShiftBucket] at hcheck
    split at hcheck
    · rename_i h
      have he := Option.some.inj hcheck
      subst w
      obtain ⟨hbase, hothers⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨other, _, hother⟩ := List.any_eq_true.mp hothers
      obtain ⟨hlen, hs⟩ := Bool.and_eq_true_iff.mp hother
      cases hshift : entryShift base other with
      | none => simp [hshift] at hs
      | some shift =>
        have hhit (v : List Turn) (hv : v.length ≤ depth) (a : preservedPhase)
            (ha : a.val = (eval action v)⁻¹ * eval action base) :
            CosetHit (eval action base) depth a.val := by
          refine cosetHit_iff.mpr ⟨a.property.2, undo inverseTurn v, ?_, ?_⟩
          · rwa [undo_length]
          · rw [eval_undo action inverseTurn inverseTurn_action, ha]
        have hfirst := hhit base (of_decide_eq_true hbase) 1 (by simp)
        have halternate := hhit other (of_decide_eq_true hlen) shift (entryShift_value hshift)
        have hclear := verifiedShiftKeys_sound exceptions examples shift (by simpa [hshift] using hs)
        have hclear' : translationClears exceptions (shift * (1 : preservedPhase)⁻¹) = true := by
          simpa using hclear
        exact solvedBy_of_coset_coverage (wordPosition base)
          (translationClears_sound hball hfirst halternate hclear') hg hphase
    · contradiction

def shallowShiftKeys (exceptions : List DensePhaseTwo) (examples : List (List Turn × List Turn))
    (depth : Nat) : Std.HashSet JobIndex :=
  let keys := verifiedShiftKeys exceptions examples
  let checked := (shallowWordBuckets depth).filterMap fun b => checkShiftBucket keys depth b.reverse
  Std.HashSet.ofList (checked.map fun w => (compactPhase w).index)

theorem shallowShiftKeys_sound {exceptions : List DensePhaseTwo}
    {examples : List (List Turn × List Turn)} {radius depth : Nat}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (w : List Turn) (hcheck : (shallowShiftKeys exceptions examples depth).contains (jobIndex (jobKey w)) = true) :
    SolvedBy (depth + radius) (eval action w) := by
  rw [shallowShiftKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at hcheck
  obtain ⟨v, hv, hk⟩ := List.mem_map.mp hcheck
  obtain ⟨bucket, _, hbucket⟩ := List.mem_filterMap.mp hv
  rw [compactPhase_index] at hk
  exact checkShiftBucket_sound hball hbucket (word_mem_cubeGroup w)
    (phaseOne_of_jobKey_eq (jobIndex_injective hk.symm))

end Rubik.Cube.Odd.HTM
