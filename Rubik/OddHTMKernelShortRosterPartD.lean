module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock12_checked : checkShortCosetBlock 384 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock13_checked : checkShortCosetBlock 416 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock14_checked : checkShortCosetBlock 448 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock15_checked : checkShortCosetBlock 480 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
