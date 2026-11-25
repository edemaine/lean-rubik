module

public import Rubik.OddHTMKernelCensusData
import Mathlib.Tactic

/-! Verify the recorded counts for a block of symmetries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census6_checked : checkCensus 6 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census7_checked : checkCensus 7 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census8_checked : checkCensus 8 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census9_checked : checkCensus 9 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census10_checked : checkCensus 10 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
