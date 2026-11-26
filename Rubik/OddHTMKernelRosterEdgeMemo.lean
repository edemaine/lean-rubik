module

public import Rubik.OddHTMKernelSixTurnCertificateBlocks

/-! Share the edge comparison of consecutive roster records with the same edge key. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

def axialEdgeComparison (edge : CoverKey) (axis : Fin 16) : Ordering :=
  let image := (fastRecordedAxialKey axis (edge, fun _ => 0)).1
  let address := recordedEdgeAddress edge
  let target := recordedEdgeAddress image
  if !selected image || decide (address < target) then .lt
  else if address == target then .eq else .gt

def axialEdgeIsMinimal : Ordering → Bool
  | .gt => false
  | _ => true

def axialEdgeIsTied : Ordering → Bool
  | .eq => true
  | _ => false

def checkTiedTwist (key : CoverKey × TwistKey) (axis : Fin 16) : Bool :=
  decide ((twistRank key.2).val ≤ (twistRank (fastRecordedAxialKey axis key).2).val)

def checkComparedAxis (twists : Bool) : Ordering → Bool
  | .lt => true
  | .eq => twists
  | .gt => false

private theorem checkComparedAxis_eq (key : CoverKey × TwistKey) (axis : Fin 16) :
    checkComparedAxis (checkTiedTwist key axis) (axialEdgeComparison key.1 axis) =
      (!selected (fastRecordedAxialKey axis key).1 || recordedAddressLE key (fastRecordedAxialKey axis key)) := by
  have same : (fastRecordedAxialKey axis (key.1, fun _ => 0)).1 =
      (fastRecordedAxialKey axis key).1 := rfl
  unfold axialEdgeComparison
  rw [same]
  cases picked : selected (fastRecordedAxialKey axis key).1
  · simp only [picked, Bool.not_false, Bool.true_or, ite_true, checkComparedAxis]
  · by_cases shorter : recordedEdgeAddress key.1 < recordedEdgeAddress (fastRecordedAxialKey axis key).1
    · simp only [picked, Bool.not_true, Bool.false_or, shorter, decide_true, ite_true,
        checkComparedAxis, recordedAddressLE, Bool.true_or]
    · by_cases tied : recordedEdgeAddress key.1 = recordedEdgeAddress (fastRecordedAxialKey axis key).1
      · simp [picked, tied, checkComparedAxis, recordedAddressLE, checkTiedTwist]
      · simp only [picked, Bool.not_true, Bool.false_or, shorter, decide_false, Bool.false_eq_true, ite_false,
          beq_eq_false_iff_ne.mpr tied, checkComparedAxis, recordedAddressLE, Bool.false_and]

private theorem allComparedAxes {α : Type} (twists : α → Bool) (choices : List (α × Ordering)) :
    (choices.all fun item => checkComparedAxis (twists item.1) item.2) =
      ((choices.all fun item => axialEdgeIsMinimal item.2) &&
        ((choices.filter fun item => axialEdgeIsTied item.2).map Prod.fst).all twists) := by
  induction choices with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨axis, order⟩ := p
    simp only [checkComparedAxis, axialEdgeIsMinimal, axialEdgeIsTied] at ih
    cases order <;>
      simp only [List.all_cons, List.filter_cons, checkComparedAxis, axialEdgeIsMinimal,
        axialEdgeIsTied, Bool.false_eq_true, ite_false, ite_true, List.map_cons,
        Bool.true_and, Bool.false_and, ih, Bool.and_left_comm]

def rosterEdgeComparisons (edge : CoverKey) : Bool × List (Fin 16) :=
  let choices := (List.finRange 16).map fun i => (i, axialEdgeComparison edge i)
  (selected edge && choices.all (axialEdgeIsMinimal ∘ Prod.snd),
    (choices.filter (axialEdgeIsTied ∘ Prod.snd)).map Prod.fst)

def checkWithRosterEdgeMemo (key : CoverKey × TwistKey) (memo : Bool × List (Fin 16)) : Bool :=
  memo.1 && memo.2.all (checkTiedTwist key)

theorem checkWithRosterEdgeMemo_eq (key : CoverKey × TwistKey) :
    checkWithRosterEdgeMemo key (rosterEdgeComparisons key.1) = checkFastCanonical key := by
  let choices := (List.finRange 16).map fun i => (i, axialEdgeComparison key.1 i)
  have outcomes := allComparedAxes (checkTiedTwist key) choices
  change ((selected key.1 && choices.all (axialEdgeIsMinimal ∘ Prod.snd)) &&
      ((choices.filter (axialEdgeIsTied ∘ Prod.snd)).map Prod.fst).all (checkTiedTwist key)) =
    checkFastCanonical key
  simp only [Function.comp_def, Bool.and_assoc]
  rw [← outcomes]
  simp only [choices, List.all_map, Function.comp_def, checkComparedAxis_eq, checkFastCanonical]

structure RosterEdgeMemo (edge : CoverKey) where
  comparisons : Bool × List (Fin 16)
  correct : comparisons = rosterEdgeComparisons edge

structure PreviousRosterEdge where
  edge : CoverKey
  memo : RosterEdgeMemo edge

def rosterEdgeMemo (prior : Option PreviousRosterEdge) (edge : CoverKey) : RosterEdgeMemo edge :=
  match prior with
  | none => ⟨rosterEdgeComparisons edge, rfl⟩
  | some saved =>
    if same : saved.edge = edge then
      ⟨saved.memo.comparisons, saved.memo.correct.trans (congrArg rosterEdgeComparisons same)⟩
    else ⟨rosterEdgeComparisons edge, rfl⟩

def checkMemoSixTurnRecords (start : Nat) (prior : Option PreviousRosterEdge) : List Nat → Bool
  | [] => true
  | offset :: rest =>
    if fits : start + offset < 28367 then
      let index : Fin 28367 := ⟨start + offset, fits⟩
      let key := recordedWordKey (sixTurnRosterWord index)
      let memo := rosterEdgeMemo prior key.1
      let witness := checkWithRosterEdgeMemo key memo.comparisons &&
        (recordedJobAddress key == sixTurnRosterRank index)
      let ordered := if h : index.val + 1 < 28367 then
        decide (sixTurnRosterRank index < sixTurnRosterRank ⟨index.val + 1, h⟩)
      else true
      witness && ordered && checkMemoSixTurnRecords start (some ⟨key.1, memo⟩) rest
    else checkMemoSixTurnRecords start prior rest

private theorem checkMemoSixTurnRecords_eq (start : Nat) (prior : Option PreviousRosterEdge)
    (offsets : List Nat) :
    checkMemoSixTurnRecords start prior offsets = offsets.all (fun offset =>
      if fits : start + offset < 28367 then checkSixTurnRosterRecord ⟨start + offset, fits⟩ else true) := by
  induction offsets generalizing prior with
  | nil => rfl
  | cons off rest ih =>
    by_cases fits : start + off < 28367
    · simp only [checkMemoSixTurnRecords, List.all_cons, dite_eq_left fits, ih,
        RosterEdgeMemo.correct, checkWithRosterEdgeMemo_eq, checkSixTurnRosterRecord]
    · simp only [checkMemoSixTurnRecords, List.all_cons, dite_eq_right fits, ih, Bool.true_and]

def checkMemoSixTurnRecordSlice (size block : Nat) : Bool :=
  checkMemoSixTurnRecords (size * block) none (List.range size)

theorem checkMemoSixTurnRecordSlice_eq (size block : Nat) :
    checkMemoSixTurnRecordSlice size block = checkFinSlice checkSixTurnRosterRecord size block :=
  checkMemoSixTurnRecords_eq (size * block) none (List.range size)

end Rubik.Cube.Odd.HTM.KernelCover
