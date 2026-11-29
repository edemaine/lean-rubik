module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart250
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart251
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart252
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart253
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart254
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart255
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart256
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart257
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart258
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart259
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle25 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1000, ahnhnaColumnBlock1001, ahnhnaColumnBlock1002, ahnhnaColumnBlock1003,
  ahnhnaColumnBlock1004, ahnhnaColumnBlock1005, ahnhnaColumnBlock1006, ahnhnaColumnBlock1007,
  ahnhnaColumnBlock1008, ahnhnaColumnBlock1009, ahnhnaColumnBlock1010, ahnhnaColumnBlock1011,
  ahnhnaColumnBlock1012, ahnhnaColumnBlock1013, ahnhnaColumnBlock1014, ahnhnaColumnBlock1015,
  ahnhnaColumnBlock1016, ahnhnaColumnBlock1017, ahnhnaColumnBlock1018, ahnhnaColumnBlock1019,
  ahnhnaColumnBlock1020, ahnhnaColumnBlock1021, ahnhnaColumnBlock1022, ahnhnaColumnBlock1023,
  ahnhnaColumnBlock1024, ahnhnaColumnBlock1025, ahnhnaColumnBlock1026, ahnhnaColumnBlock1027,
  ahnhnaColumnBlock1028, ahnhnaColumnBlock1029, ahnhnaColumnBlock1030, ahnhnaColumnBlock1031,
  ahnhnaColumnBlock1032, ahnhnaColumnBlock1033, ahnhnaColumnBlock1034, ahnhnaColumnBlock1035,
  ahnhnaColumnBlock1036, ahnhnaColumnBlock1037, ahnhnaColumnBlock1038, ahnhnaColumnBlock1039
], rfl⟩

theorem ahnhnaColumnBundle25_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1000 + i.val)) (ahnhnaColumnBundle25.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1000_checked
  · exact ahnhnaColumnBlock1001_checked
  · exact ahnhnaColumnBlock1002_checked
  · exact ahnhnaColumnBlock1003_checked
  · exact ahnhnaColumnBlock1004_checked
  · exact ahnhnaColumnBlock1005_checked
  · exact ahnhnaColumnBlock1006_checked
  · exact ahnhnaColumnBlock1007_checked
  · exact ahnhnaColumnBlock1008_checked
  · exact ahnhnaColumnBlock1009_checked
  · exact ahnhnaColumnBlock1010_checked
  · exact ahnhnaColumnBlock1011_checked
  · exact ahnhnaColumnBlock1012_checked
  · exact ahnhnaColumnBlock1013_checked
  · exact ahnhnaColumnBlock1014_checked
  · exact ahnhnaColumnBlock1015_checked
  · exact ahnhnaColumnBlock1016_checked
  · exact ahnhnaColumnBlock1017_checked
  · exact ahnhnaColumnBlock1018_checked
  · exact ahnhnaColumnBlock1019_checked
  · exact ahnhnaColumnBlock1020_checked
  · exact ahnhnaColumnBlock1021_checked
  · exact ahnhnaColumnBlock1022_checked
  · exact ahnhnaColumnBlock1023_checked
  · exact ahnhnaColumnBlock1024_checked
  · exact ahnhnaColumnBlock1025_checked
  · exact ahnhnaColumnBlock1026_checked
  · exact ahnhnaColumnBlock1027_checked
  · exact ahnhnaColumnBlock1028_checked
  · exact ahnhnaColumnBlock1029_checked
  · exact ahnhnaColumnBlock1030_checked
  · exact ahnhnaColumnBlock1031_checked
  · exact ahnhnaColumnBlock1032_checked
  · exact ahnhnaColumnBlock1033_checked
  · exact ahnhnaColumnBlock1034_checked
  · exact ahnhnaColumnBlock1035_checked
  · exact ahnhnaColumnBlock1036_checked
  · exact ahnhnaColumnBlock1037_checked
  · exact ahnhnaColumnBlock1038_checked
  · exact ahnhnaColumnBlock1039_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
