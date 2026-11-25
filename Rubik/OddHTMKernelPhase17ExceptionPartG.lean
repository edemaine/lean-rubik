module

public import Rubik.OddHTMKernelPhase17ExceptionData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock30_checked : checkExceptionImageBlock 960 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock31_checked : checkExceptionImageBlock 992 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock32_checked : checkExceptionImageBlock 1024 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock33_checked : checkExceptionImageBlock 1056 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock34_checked : checkExceptionImageBlock 1088 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
