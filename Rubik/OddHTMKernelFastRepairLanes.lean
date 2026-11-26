module

public import Rubik.OddHTMKernelCosetLaneCoverage
import Mathlib.Tactic

/-! Index saved positions by the checked rank parity and middle-lane tables. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192

def restoreMiddleTable (isEven : Bool) (i : Fin 12) : Fin 24 :=
  if isEven then (#v[0, 3, 5, 7, 8, 10, 14, 13, 16, 22, 19, 20] : Vector (Fin 24) 12)[i.val]
  else (#v[1, 2, 4, 6, 9, 11, 15, 12, 17, 23, 18, 21] : Vector (Fin 24) 12)[i.val]

theorem restoreMiddleTable_eq (isEven : Bool) (i : Fin 12) :
    restoreMiddleTable isEven i = restoreMiddle isEven i := by
  cases isEven <;> fin_cases i <;> decide +kernel

private theorem recordedRankEven (i : Fin 40320) :
    phaseEvenRankMask8.testBit i.val = even ((permIndex 8).symm i) := by
  rw [phaseEvenRankMask8_correct]
  have h := evenRankMask_testBit 8 ((permIndex 8).symm i)
  have same := congrArg (fun k : Fin (Nat.factorial 8) => (evenRankMask 8).testBit k.val)
    ((permIndex 8).apply_symm_apply i)
  exact same.symm.trans h

def pairedMiddleFromRank (position : DensePhaseTwo) : Fin 24 :=
  restoreMiddleTable (phaseEvenRankMask8.testBit position.1.val == phaseEvenRankMask8.testBit position.2.1.val)
    position.2.2

theorem pairedMiddleFromRank_eq (position : DensePhaseTwo) :
    pairedMiddleFromRank position = (pairedOfLegacy position).2.2 := by
  simp only [pairedMiddleFromRank, restoreMiddleTable_eq, recordedRankEven, pairedOfLegacy]

def cosetRepairLaneFast (points : List DensePhaseTwo) (corner : Fin 40320) (m : Fin 24) : Nat :=
  rawColumnHoleMask ((points.filter fun q => (q.1 == corner) && (pairedMiddleFromRank q == m)).map
    (fun q => q.2.1))

theorem cosetRepairLaneFast_eq (points : List DensePhaseTwo) (corner : Fin 40320) (m : Fin 24) :
    cosetRepairLaneFast points corner m = cosetRepairLane points corner m := by
  simp only [cosetRepairLaneFast, cosetRepairLane, pairedMiddleFromRank_eq]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
