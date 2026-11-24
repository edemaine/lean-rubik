module

public import Rubik.OddHTMSharedPrefix
import Mathlib.Tactic

/-! Reuse the base word and rank permutations directly when a certificate
supplies many individual solutions in the same coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace FastPoints

def preparedEntryShift (base : List Turn) : List Turn → Option preservedPhase :=
  let p := wordPosition base
  let key := (compactPhase base).index
  fun other =>
    let q := wordPosition other
    if h : key = (compactPhase other).index then
      some ⟨(q⁻¹ * p).val, (q⁻¹ * p).property, phaseOne_eq_iff.mp
        (phaseOne_of_jobKey_eq (jobIndex_injective (by simpa only [key, compactPhase_index] using h)))⟩
    else none

theorem preparedEntryShift_eq (base other : List Turn) :
    preparedEntryShift base other = entryShift base other := rfl

def permRank8 (p : Equiv.Perm (Fin 8)) : Fin 40320 :=
  ⟨rankImages 8 (Vector.ofFn fun i => (p i).val), by
    rw [rankImages_perm]
    exact ((permIndex 8) p).isLt⟩

theorem permRank8_eq (p : Equiv.Perm (Fin 8)) : permRank8 p = permIndex 8 p :=
  Fin.ext (rankImages_perm 8 p)

def rowCoordsFast (a : preservedPhase) : DensePhaseTwo :=
  let p := phaseCoordinates a
  (permRank8 (phaseCornerIndex.permCongr p.1), permRank8 (phaseEdgeIndex.permCongr p.2.1),
    ((Equiv.embeddingCongr (.refl _) phaseMiddleIndex).trans middleIndex) p.2.2)

theorem rowCoordsFast_eq (a : preservedPhase) : rowCoordsFast a = rowCoords a := by
  simp only [rowCoordsFast, rowCoords, permRank8_eq]
  rfl

def pointCoords (base : List Turn) (budget : Nat) (words : List (List Turn)) : List DensePhaseTwo :=
  let shift := preparedEntryShift base
  words.filterMap fun w =>
    if w.length ≤ budget then (shift w).map (fun a => rowCoordsFast a⁻¹) else none

theorem pointCoords_eq (base : List Turn) (budget : Nat) (words : List (List Turn)) :
    pointCoords base budget words = (entryShiftsThrough base budget words).map (fun a => rowCoords a⁻¹) := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [pointCoords, entryShiftsThrough, List.filterMap_cons, preparedEntryShift_eq, rowCoordsFast_eq] at ih ⊢
    by_cases hd : w.length ≤ budget
    · cases entryShift base w <;> simp only [hd, ite_true, Option.map_none,
        Option.map_some, List.map_cons, ih]
    · simp only [hd, ite_false, ih]

def checkPatch (rows : Array MissingRow) (base : List Turn) (budget : Nat)
    (words : List (List Turn)) : Bool :=
  let points := Std.HashSet.ofList (pointCoords base budget words)
  rows.all fun r => (List.finRange 12).all fun m =>
    !r.mask.toNat.testBit m.val || points.contains (r.corner, r.edge, m)

theorem checkPatch_eq (rows : Array MissingRow) (base : List Turn) (budget : Nat)
    (words : List (List Turn)) :
    checkPatch rows base budget words = checkPointPatch rows (entryShiftsThrough base budget words) := by
  simp only [checkPatch, checkPointPatch, pointCoords_eq]

def checkWithPrefix (certificate : PointPatchedJob) (window : PackedLayerWindow) (n : Nat)
    (pull : preservedPhase → RowPull) (rows : SharedPrefix.PrefixEntries → Array MissingRow) : Bool :=
  let j := certificate.job
  let shifts := SharedPrefix.groupedEntries j.base window.layers j.groups
  j.groups.length == window.layers.length &&
    j.base.length ≤ window.main.entryDepth && j.primary.length ≤ window.main.entryDepth &&
    match entryShift j.base j.primary with
    | none => false
    | some a =>
      let remaining := SharedPrefix.subtractAdaptive
        (SharedPrefix.checksFor (window.layers.drop n) (shifts.drop n))
        (rows (a, shifts.take n)) pull
      checkPatch remaining j.base (window.main.entryDepth + window.main.radius) certificate.points

theorem checkWithPrefix_eq (j : PointPatchedJob) (window : PackedLayerWindow) (n : Nat)
    (pull : preservedPhase → RowPull) (rows : SharedPrefix.PrefixEntries → Array MissingRow) :
    checkWithPrefix j window n pull rows = SharedPrefix.checkWithPrefix j window n pull rows := by
  simp only [checkWithPrefix, SharedPrefix.checkWithPrefix, checkPatch_eq]
  rfl

def jobsCheck (batches : List (List PointPatchedJob)) (window : PackedLayerWindow)
    (n : Nat) : Bool :=
  let pulls := SharedPrefix.pullTables batches.flatten window n
  let residuals := SharedPrefix.residualTables batches.flatten window pulls.get
  SharedPrefix.allTasks batches fun batch =>
    let reference := batch.head?.bind fun j => SharedPrefix.jobPrefix j.job window n
    let rows := SharedPrefix.withSharedPrefix (window.layers.take n) pulls.get residuals.get reference
    batch.all fun j => checkWithPrefix j window n pulls.get rows

theorem jobsCheck_eq (batches : List (List PointPatchedJob)) (window : PackedLayerWindow) (n : Nat) :
    jobsCheck batches window n = SharedPrefix.jobsCheck batches window n := by
  simp only [jobsCheck, SharedPrefix.jobsCheck, checkWithPrefix_eq]

end FastPoints
end Rubik.Cube.Odd.HTM
