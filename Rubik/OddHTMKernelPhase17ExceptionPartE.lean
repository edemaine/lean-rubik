module

public import Rubik.OddHTMKernelPhase17ExceptionData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock20_checked : checkExceptionImageBlock 640 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock21_checked : checkExceptionImageBlock 672 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock22_checked : checkExceptionImageBlock 704 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock23_checked : checkExceptionImageBlock 736 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock24_checked : checkExceptionImageBlock 768 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
