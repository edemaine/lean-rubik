module

public import Rubik.OddHTMKernelCensusData
import Mathlib.Tactic

/-! Verify the recorded counts for a block of symmetries. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census1_checked : checkCensus 1 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census2_checked : checkCensus 2 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census3_checked : checkCensus 3 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census4_checked : checkCensus 4 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem census5_checked : checkCensus 5 = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
