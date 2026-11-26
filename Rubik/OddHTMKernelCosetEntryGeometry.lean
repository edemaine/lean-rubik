module

public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelMiddleRankProduct
public import Rubik.OddHTMRoutedPhaseImageCheckedRoutes
import Mathlib.Tactic

/-! Verify a saved coset entry and the coordinate actions of its subgroup adjustment. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

structure CosetEntryGeometry where
  entry : CosetEntryWord
  cornerImage : Vector (Fin 8) 8
  edgeWord : List (Fin 10)
  middleRank : Fin 24

def CosetEntryGeometry.check (saved : CosetEntryGeometry) (base : List (Fin 18))
    (minLength maxLength : Nat) : Bool :=
  let adjustment := routedPhaseWord saved.entry.shift
  saved.entry.check base &&
    decide (minLength ≤ saved.entry.moves.length ∧ saved.entry.moves.length ≤ maxLength) &&
    (List.finRange 8).all (fun i => saved.cornerImage[i.val] == corners adjustment i) &&
    (List.finRange 8).all (fun i => edges (routedPhaseWord saved.edgeWord) i == edges adjustment i) &&
    (saved.middleRank == rankedMiddlePermutation (middle adjustment))

theorem CosetEntryGeometry.entry_checked {saved : CosetEntryGeometry} {base : List (Fin 18)}
    {minLength maxLength : Nat} (checked : saved.check base minLength maxLength = true) :
    saved.entry.check base = true := by
  simp only [CosetEntryGeometry.check, Bool.and_eq_true] at checked
  exact checked.1.1.1.1

theorem CosetEntryGeometry.length_bounds {saved : CosetEntryGeometry} {base : List (Fin 18)}
    {minLength maxLength : Nat} (checked : saved.check base minLength maxLength = true) :
    minLength ≤ saved.entry.moves.length ∧ saved.entry.moves.length ≤ maxLength := by
  simp only [CosetEntryGeometry.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked.1.1.1.2

theorem CosetEntryGeometry.corner_correct {saved : CosetEntryGeometry} {base : List (Fin 18)}
    {minLength maxLength : Nat} (checked : saved.check base minLength maxLength = true) (i : Fin 8) :
    saved.cornerImage[i.val] = corners (routedPhaseWord saved.entry.shift) i := by
  simp only [CosetEntryGeometry.check, Bool.and_eq_true] at checked
  exact beq_iff_eq.mp (List.all_eq_true.mp checked.1.1.2 i (List.mem_finRange i))

def CosetEntryGeometry.middlePull (saved : CosetEntryGeometry) (lane : Fin 24) : Fin 24 :=
  recordedMiddleProduct saved.middleRank lane

theorem CosetEntryGeometry.middlePull_correct {saved : CosetEntryGeometry} {base : List (Fin 18)}
    {minLength maxLength : Nat} (checked : saved.check base minLength maxLength = true) (lane : Fin 24) :
    saved.middlePull lane = (step (routedPhaseWord saved.entry.shift) (0, 0, lane)).2.2 := by
  simp only [CosetEntryGeometry.check, Bool.and_eq_true] at checked
  unfold CosetEntryGeometry.middlePull
  rw [beq_iff_eq.mp checked.2]
  exact recordedMiddleProduct_step _ _

def CosetEntryGeometry.edgeRoute (saved : CosetEntryGeometry) : RawColumnRoute :=
  rawPhaseRouteWord phaseRawMoveRoute saved.edgeWord

theorem CosetEntryGeometry.edgeRoute_valid {saved : CosetEntryGeometry} {base : List (Fin 18)}
    {minLength maxLength : Nat} (checked : saved.check base minLength maxLength = true) :
    saved.edgeRoute.Valid (rawEdgeMul (routedPhaseWord saved.entry.shift)) := by
  have edgeEq : edges (routedPhaseWord saved.edgeWord) = edges (routedPhaseWord saved.entry.shift) := by
    apply Equiv.ext
    intro i
    simp only [CosetEntryGeometry.check, Bool.and_eq_true] at checked
    exact beq_iff_eq.mp (List.all_eq_true.mp checked.1.2 i (List.mem_finRange i))
  have rankEq : rawEdgeMul (routedPhaseWord saved.edgeWord) =
      rawEdgeMul (routedPhaseWord saved.entry.shift) := by
    funext i
    simp only [rawEdgeMul, edgeEq]
    rfl
  rw [← rankEq]
  exact rawPhaseRouteWord_valid phaseRawMoveRoute_valid saved.edgeWord

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
