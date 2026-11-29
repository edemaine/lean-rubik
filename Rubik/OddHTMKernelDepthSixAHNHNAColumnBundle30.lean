module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart300
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart301
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart302
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart303
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart304
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart305
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart306
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart307
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart308
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart309
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle30 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1200, ahnhnaColumnBlock1201, ahnhnaColumnBlock1202, ahnhnaColumnBlock1203,
  ahnhnaColumnBlock1204, ahnhnaColumnBlock1205, ahnhnaColumnBlock1206, ahnhnaColumnBlock1207,
  ahnhnaColumnBlock1208, ahnhnaColumnBlock1209, ahnhnaColumnBlock1210, ahnhnaColumnBlock1211,
  ahnhnaColumnBlock1212, ahnhnaColumnBlock1213, ahnhnaColumnBlock1214, ahnhnaColumnBlock1215,
  ahnhnaColumnBlock1216, ahnhnaColumnBlock1217, ahnhnaColumnBlock1218, ahnhnaColumnBlock1219,
  ahnhnaColumnBlock1220, ahnhnaColumnBlock1221, ahnhnaColumnBlock1222, ahnhnaColumnBlock1223,
  ahnhnaColumnBlock1224, ahnhnaColumnBlock1225, ahnhnaColumnBlock1226, ahnhnaColumnBlock1227,
  ahnhnaColumnBlock1228, ahnhnaColumnBlock1229, ahnhnaColumnBlock1230, ahnhnaColumnBlock1231,
  ahnhnaColumnBlock1232, ahnhnaColumnBlock1233, ahnhnaColumnBlock1234, ahnhnaColumnBlock1235,
  ahnhnaColumnBlock1236, ahnhnaColumnBlock1237, ahnhnaColumnBlock1238, ahnhnaColumnBlock1239
], rfl⟩

theorem ahnhnaColumnBundle30_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1200 + i.val)) (ahnhnaColumnBundle30.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1200_checked
  · exact ahnhnaColumnBlock1201_checked
  · exact ahnhnaColumnBlock1202_checked
  · exact ahnhnaColumnBlock1203_checked
  · exact ahnhnaColumnBlock1204_checked
  · exact ahnhnaColumnBlock1205_checked
  · exact ahnhnaColumnBlock1206_checked
  · exact ahnhnaColumnBlock1207_checked
  · exact ahnhnaColumnBlock1208_checked
  · exact ahnhnaColumnBlock1209_checked
  · exact ahnhnaColumnBlock1210_checked
  · exact ahnhnaColumnBlock1211_checked
  · exact ahnhnaColumnBlock1212_checked
  · exact ahnhnaColumnBlock1213_checked
  · exact ahnhnaColumnBlock1214_checked
  · exact ahnhnaColumnBlock1215_checked
  · exact ahnhnaColumnBlock1216_checked
  · exact ahnhnaColumnBlock1217_checked
  · exact ahnhnaColumnBlock1218_checked
  · exact ahnhnaColumnBlock1219_checked
  · exact ahnhnaColumnBlock1220_checked
  · exact ahnhnaColumnBlock1221_checked
  · exact ahnhnaColumnBlock1222_checked
  · exact ahnhnaColumnBlock1223_checked
  · exact ahnhnaColumnBlock1224_checked
  · exact ahnhnaColumnBlock1225_checked
  · exact ahnhnaColumnBlock1226_checked
  · exact ahnhnaColumnBlock1227_checked
  · exact ahnhnaColumnBlock1228_checked
  · exact ahnhnaColumnBlock1229_checked
  · exact ahnhnaColumnBlock1230_checked
  · exact ahnhnaColumnBlock1231_checked
  · exact ahnhnaColumnBlock1232_checked
  · exact ahnhnaColumnBlock1233_checked
  · exact ahnhnaColumnBlock1234_checked
  · exact ahnhnaColumnBlock1235_checked
  · exact ahnhnaColumnBlock1236_checked
  · exact ahnhnaColumnBlock1237_checked
  · exact ahnhnaColumnBlock1238_checked
  · exact ahnhnaColumnBlock1239_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
