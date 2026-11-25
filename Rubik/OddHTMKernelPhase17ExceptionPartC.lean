module

public import Rubik.OddHTMKernelPhase17ExceptionData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock10_checked : checkExceptionImageBlock 320 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock11_checked : checkExceptionImageBlock 352 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock12_checked : checkExceptionImageBlock 384 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock13_checked : checkExceptionImageBlock 416 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock14_checked : checkExceptionImageBlock 448 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
