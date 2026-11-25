module

public import Rubik.OddHTMKernelCensusData
import Mathlib.Tactic

/-! Verify the recorded counts for a block of symmetries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census11_checked : checkCensus 11 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census12_checked : checkCensus 12 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census13_checked : checkCensus 13 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census14_checked : checkCensus 14 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census15_checked : checkCensus 15 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
