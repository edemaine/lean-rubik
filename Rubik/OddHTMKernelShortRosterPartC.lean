module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock8_checked : checkShortCosetBlock 256 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock9_checked : checkShortCosetBlock 288 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock10_checked : checkShortCosetBlock 320 = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem shortCosetJobBlock11_checked : checkShortCosetBlock 352 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
