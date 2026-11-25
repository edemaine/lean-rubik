module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetShifts_clear (i : Fin 16) :
    checkShiftClearsPairs (shortCosetShift i).1 (shortCosetShift i).2.1 = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM
