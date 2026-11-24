module

public import Rubik.OddHTMShallowJobs
public import Rubik.OddHTMShortJobs
import Mathlib.Tactic

/-! Later entry paths can resolve the exceptions of an earlier entry.
All of them query a shared phase-two bitmap for the smaller budget. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def phaseTwoLayer (radius : Nat) : ByteArray :=
  parallelRowPasses phaseTwoRowPulls (rowSingleton (rowCoords (1 : preservedPhase))) radius

theorem phaseTwoLayer_sound (radius : Nat) : RowSound 1 radius (phaseTwoLayer radius) := by
  have hhit : CosetHit 1 0 (1 : preservedPhase).val := by
    refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, [], by simp, ?_⟩
    simp
  simpa only [Nat.zero_add, phaseTwoLayer] using
    parallelRowPasses_sound (rowSingleton_sound 1 0 (1 : preservedPhase) hhit) radius

def checkLayerPatch (exceptions : List DensePhaseTwo) (early late : List preservedPhase)
    (layer : ByteArray) : Bool :=
  let ranks := TranslationRanks.ofRows exceptions
  checkTranslatedBallsWith exceptions early fun a =>
    let offsets := late.map (fun b => cachedDenseStep ranks (b * a⁻¹))
    fun q => offsets.any fun step => rowMarked layer (step.apply q)

theorem checkLayerPatch_sound {exceptions : List DensePhaseTwo}
    {early late : List preservedPhase} {layer : ByteArray}
    {p : PositionPerm} {depth radius laterDepth laterRadius : Nat}
    (hball : checkPhaseTwoExcept radius exceptions = true)
    (hlayer : RowSound 1 laterRadius layer)
    (hearly : ∀ a ∈ early, CosetHit p depth a.val)
    (hlate : ∀ b ∈ late, CosetHit p laterDepth b.val)
    (hbudget : laterDepth + laterRadius ≤ depth + radius)
    (hcheck : checkLayerPatch exceptions early late layer = true) (g : preservedPhase) :
    CosetHit p (depth + radius) g.val := by
  refine checkTranslatedBallsWith_sound hball hearly ?_ hcheck g
  intro a _ target hpatch
  obtain ⟨step, hs, hmark⟩ := List.any_eq_true.mp hpatch
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  rw [cachedDenseStep_eq] at hmark
  have hstep : denseStep (b * a⁻¹) (rowCoords (a * target⁻¹)) =
      rowCoords (b * target⁻¹) := by
    rw [show denseStep (b * a⁻¹) (rowCoords (a * target⁻¹)) =
      rowCoords ((b * a⁻¹) * (a * target⁻¹)) from denseStep_correct _ _]
    rw [show (b * a⁻¹) * (a * target⁻¹) = b * target⁻¹ by group]
  rw [hstep] at hmark
  have hh := cosetHit_of_translated_ball (hlate b hb) (hlayer _ hmark)
  exact ⟨hh.1, solvedBy_mono hh.2 hbudget⟩

/-- Keep a representative of a depth-three bucket when its 17-move
exceptions can all be covered by entry paths through depth four. -/
def checkPatchedBucket (exceptions : List DensePhaseTwo) (layer : ByteArray)
    (bucket : List (List Turn)) : Option (List Turn) :=
  match bucket.find? (fun w => decide (w.length ≤ 3)) with
  | none => none
  | some w =>
    let p := wordPosition w
    let entries := bucket.map (undo inverseTurn)
    if checkLayerPatch exceptions (verifiedEntryHits p 3 entries) (verifiedEntryHits p 4 entries) layer
      then some w
      else none

theorem checkPatchedBucket_sound {exceptions : List DensePhaseTwo} {layer : ByteArray}
    {bucket : List (List Turn)} {w : List Turn}
    (hball : checkPhaseTwoExcept 17 exceptions = true) (hlayer : RowSound 1 16 layer)
    (hcheck : checkPatchedBucket exceptions layer bucket = some w)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hphase : phaseOne g = phaseOne (eval action w)) :
    SolvedBy 20 g := by
  cases hv : bucket.find? (fun v => decide (v.length ≤ 3)) with
  | none => simp [checkPatchedBucket, hv] at hcheck
  | some v =>
    simp only [checkPatchedBucket, hv] at hcheck
    split at hcheck
    · rename_i hpatch
      have he := Option.some.inj hcheck
      subst w
      let p := wordPosition v
      let entries := bucket.map (undo inverseTurn)
      apply solvedBy_of_coset_coverage p _ hg hphase
      exact checkLayerPatch_sound hball hlayer (verifiedEntryHits_sound p 3 entries)
        (verifiedEntryHits_sound p 4 entries) (by decide) hpatch
    · contradiction

def patchedShallowKeys (exceptions : List DensePhaseTwo) (layer : ByteArray) :
    Std.HashSet JobIndex :=
  let checked := (shallowWordBuckets 4).filterMap (checkPatchedBucket exceptions layer)
  Std.HashSet.ofList (checked.map fun w => jobIndex (jobKey w))

theorem patchedShallowKeys_sound {exceptions : List DensePhaseTwo} {layer : ByteArray}
    (hball : checkPhaseTwoExcept 17 exceptions = true) (hlayer : RowSound 1 16 layer)
    (w : List Turn) (hcheck : (patchedShallowKeys exceptions layer).contains (jobIndex (jobKey w)) = true) :
    SolvedBy 20 (eval action w) := by
  rw [patchedShallowKeys, Std.HashSet.contains_ofList, List.contains_iff_mem] at hcheck
  obtain ⟨v, hv, hk⟩ := List.mem_map.mp hcheck
  obtain ⟨bucket, _, hbucket⟩ := List.mem_filterMap.mp hv
  exact checkPatchedBucket_sound hball hlayer hbucket (word_mem_cubeGroup w)
    (phaseOne_of_jobKey_eq (jobIndex_injective hk.symm))

end Rubik.Cube.Odd.HTM
