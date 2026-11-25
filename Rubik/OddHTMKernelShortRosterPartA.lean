module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock0_checked : checkShortCosetBlock 0 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock1_checked : checkShortCosetBlock 32 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock2_checked : checkShortCosetBlock 64 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock3_checked : checkShortCosetBlock 96 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
