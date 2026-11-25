module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock4_checked : checkShortCosetBlock 128 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock5_checked : checkShortCosetBlock 160 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock6_checked : checkShortCosetBlock 192 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock7_checked : checkShortCosetBlock 224 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
