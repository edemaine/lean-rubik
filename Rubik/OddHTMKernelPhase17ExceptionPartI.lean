module

public import Rubik.OddHTMKernelPhase17ExceptionData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock40_checked : checkExceptionImageBlock 1280 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock41_checked : checkExceptionImageBlock 1312 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock42_checked : checkExceptionImageBlock 1344 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
