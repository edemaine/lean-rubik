module

public import Rubik.OddHTMShortJobs
public meta import Rubik.OddHTMShortJobs
public meta import Rubik.OddHTMPhaseDecode
public meta import Rubik.OddHTMRowVerify
public meta import Rubik.OddHTMRowInsert
public meta import Rubik.OddHTMRowParallel
public meta import Rubik.OddHTMRowBitmap
public meta import Rubik.OddHTMDenseVerify
public meta import Rubik.OddHTMDenseSearch
public meta import RubikKernel.RowBitmap
public meta import RubikKernel.RowParallel
import Mathlib.Tactic

/-! A coset outside the two-move entry table. The full checker searches
for entry paths through depth three and propagates their hits for
seventeen more moves. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def threeMoveJob : CosetJob where
  representative := [((.x, true), .positive), ((.x, false), .positive), ((.y, true), .positive)]
  searchDepth := 3
  passes := 17
  residual := []

set_option maxRecDepth 8192 in
theorem threeMoveJob_not_short : checkShortCoset (phaseOne threeMoveJob.position) = false := by
  decide +native

set_option maxRecDepth 8192 in
theorem threeMoveJob_checked : checkRowCoset (fun _ => 0) 20 threeMoveJob = true := by
  decide +native

theorem threeMoveCoset_solved {g : PositionPerm} (hg : g ∈ cubeGroup)
    (hc : phaseOne g = phaseOne threeMoveJob.position) : SolvedBy 20 g :=
  checkRowCoset_sound threeMoveJob_checked hg hc

end Rubik.Cube.Odd.HTM
