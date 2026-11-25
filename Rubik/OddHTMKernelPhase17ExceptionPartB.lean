module

public import Rubik.OddHTMKernelPhase17ExceptionData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock5_checked : checkExceptionImageBlock 160 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock6_checked : checkExceptionImageBlock 192 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock7_checked : checkExceptionImageBlock 224 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock8_checked : checkExceptionImageBlock 256 = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem exceptionImageBlock9_checked : checkExceptionImageBlock 288 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
