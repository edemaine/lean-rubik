module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart230
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart231
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart232
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart233
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart234
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart235
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart236
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart237
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart238
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart239
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle23 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock920, ahnhnaColumnBlock921, ahnhnaColumnBlock922, ahnhnaColumnBlock923,
  ahnhnaColumnBlock924, ahnhnaColumnBlock925, ahnhnaColumnBlock926, ahnhnaColumnBlock927,
  ahnhnaColumnBlock928, ahnhnaColumnBlock929, ahnhnaColumnBlock930, ahnhnaColumnBlock931,
  ahnhnaColumnBlock932, ahnhnaColumnBlock933, ahnhnaColumnBlock934, ahnhnaColumnBlock935,
  ahnhnaColumnBlock936, ahnhnaColumnBlock937, ahnhnaColumnBlock938, ahnhnaColumnBlock939,
  ahnhnaColumnBlock940, ahnhnaColumnBlock941, ahnhnaColumnBlock942, ahnhnaColumnBlock943,
  ahnhnaColumnBlock944, ahnhnaColumnBlock945, ahnhnaColumnBlock946, ahnhnaColumnBlock947,
  ahnhnaColumnBlock948, ahnhnaColumnBlock949, ahnhnaColumnBlock950, ahnhnaColumnBlock951,
  ahnhnaColumnBlock952, ahnhnaColumnBlock953, ahnhnaColumnBlock954, ahnhnaColumnBlock955,
  ahnhnaColumnBlock956, ahnhnaColumnBlock957, ahnhnaColumnBlock958, ahnhnaColumnBlock959
], rfl⟩

theorem ahnhnaColumnBundle23_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (920 + i.val)) (ahnhnaColumnBundle23.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock920_checked
  · exact ahnhnaColumnBlock921_checked
  · exact ahnhnaColumnBlock922_checked
  · exact ahnhnaColumnBlock923_checked
  · exact ahnhnaColumnBlock924_checked
  · exact ahnhnaColumnBlock925_checked
  · exact ahnhnaColumnBlock926_checked
  · exact ahnhnaColumnBlock927_checked
  · exact ahnhnaColumnBlock928_checked
  · exact ahnhnaColumnBlock929_checked
  · exact ahnhnaColumnBlock930_checked
  · exact ahnhnaColumnBlock931_checked
  · exact ahnhnaColumnBlock932_checked
  · exact ahnhnaColumnBlock933_checked
  · exact ahnhnaColumnBlock934_checked
  · exact ahnhnaColumnBlock935_checked
  · exact ahnhnaColumnBlock936_checked
  · exact ahnhnaColumnBlock937_checked
  · exact ahnhnaColumnBlock938_checked
  · exact ahnhnaColumnBlock939_checked
  · exact ahnhnaColumnBlock940_checked
  · exact ahnhnaColumnBlock941_checked
  · exact ahnhnaColumnBlock942_checked
  · exact ahnhnaColumnBlock943_checked
  · exact ahnhnaColumnBlock944_checked
  · exact ahnhnaColumnBlock945_checked
  · exact ahnhnaColumnBlock946_checked
  · exact ahnhnaColumnBlock947_checked
  · exact ahnhnaColumnBlock948_checked
  · exact ahnhnaColumnBlock949_checked
  · exact ahnhnaColumnBlock950_checked
  · exact ahnhnaColumnBlock951_checked
  · exact ahnhnaColumnBlock952_checked
  · exact ahnhnaColumnBlock953_checked
  · exact ahnhnaColumnBlock954_checked
  · exact ahnhnaColumnBlock955_checked
  · exact ahnhnaColumnBlock956_checked
  · exact ahnhnaColumnBlock957_checked
  · exact ahnhnaColumnBlock958_checked
  · exact ahnhnaColumnBlock959_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
