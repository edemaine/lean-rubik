module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart260
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart261
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart262
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart263
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart264
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart265
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart266
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart267
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart268
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart269
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle26 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1040, ahnhnaColumnBlock1041, ahnhnaColumnBlock1042, ahnhnaColumnBlock1043,
  ahnhnaColumnBlock1044, ahnhnaColumnBlock1045, ahnhnaColumnBlock1046, ahnhnaColumnBlock1047,
  ahnhnaColumnBlock1048, ahnhnaColumnBlock1049, ahnhnaColumnBlock1050, ahnhnaColumnBlock1051,
  ahnhnaColumnBlock1052, ahnhnaColumnBlock1053, ahnhnaColumnBlock1054, ahnhnaColumnBlock1055,
  ahnhnaColumnBlock1056, ahnhnaColumnBlock1057, ahnhnaColumnBlock1058, ahnhnaColumnBlock1059,
  ahnhnaColumnBlock1060, ahnhnaColumnBlock1061, ahnhnaColumnBlock1062, ahnhnaColumnBlock1063,
  ahnhnaColumnBlock1064, ahnhnaColumnBlock1065, ahnhnaColumnBlock1066, ahnhnaColumnBlock1067,
  ahnhnaColumnBlock1068, ahnhnaColumnBlock1069, ahnhnaColumnBlock1070, ahnhnaColumnBlock1071,
  ahnhnaColumnBlock1072, ahnhnaColumnBlock1073, ahnhnaColumnBlock1074, ahnhnaColumnBlock1075,
  ahnhnaColumnBlock1076, ahnhnaColumnBlock1077, ahnhnaColumnBlock1078, ahnhnaColumnBlock1079
], rfl⟩

theorem ahnhnaColumnBundle26_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1040 + i.val)) (ahnhnaColumnBundle26.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1040_checked
  · exact ahnhnaColumnBlock1041_checked
  · exact ahnhnaColumnBlock1042_checked
  · exact ahnhnaColumnBlock1043_checked
  · exact ahnhnaColumnBlock1044_checked
  · exact ahnhnaColumnBlock1045_checked
  · exact ahnhnaColumnBlock1046_checked
  · exact ahnhnaColumnBlock1047_checked
  · exact ahnhnaColumnBlock1048_checked
  · exact ahnhnaColumnBlock1049_checked
  · exact ahnhnaColumnBlock1050_checked
  · exact ahnhnaColumnBlock1051_checked
  · exact ahnhnaColumnBlock1052_checked
  · exact ahnhnaColumnBlock1053_checked
  · exact ahnhnaColumnBlock1054_checked
  · exact ahnhnaColumnBlock1055_checked
  · exact ahnhnaColumnBlock1056_checked
  · exact ahnhnaColumnBlock1057_checked
  · exact ahnhnaColumnBlock1058_checked
  · exact ahnhnaColumnBlock1059_checked
  · exact ahnhnaColumnBlock1060_checked
  · exact ahnhnaColumnBlock1061_checked
  · exact ahnhnaColumnBlock1062_checked
  · exact ahnhnaColumnBlock1063_checked
  · exact ahnhnaColumnBlock1064_checked
  · exact ahnhnaColumnBlock1065_checked
  · exact ahnhnaColumnBlock1066_checked
  · exact ahnhnaColumnBlock1067_checked
  · exact ahnhnaColumnBlock1068_checked
  · exact ahnhnaColumnBlock1069_checked
  · exact ahnhnaColumnBlock1070_checked
  · exact ahnhnaColumnBlock1071_checked
  · exact ahnhnaColumnBlock1072_checked
  · exact ahnhnaColumnBlock1073_checked
  · exact ahnhnaColumnBlock1074_checked
  · exact ahnhnaColumnBlock1075_checked
  · exact ahnhnaColumnBlock1076_checked
  · exact ahnhnaColumnBlock1077_checked
  · exact ahnhnaColumnBlock1078_checked
  · exact ahnhnaColumnBlock1079_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
