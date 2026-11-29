module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart220
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart221
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart222
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart223
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart224
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart225
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart226
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart227
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart228
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart229
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle22 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock880, ahnhnaColumnBlock881, ahnhnaColumnBlock882, ahnhnaColumnBlock883,
  ahnhnaColumnBlock884, ahnhnaColumnBlock885, ahnhnaColumnBlock886, ahnhnaColumnBlock887,
  ahnhnaColumnBlock888, ahnhnaColumnBlock889, ahnhnaColumnBlock890, ahnhnaColumnBlock891,
  ahnhnaColumnBlock892, ahnhnaColumnBlock893, ahnhnaColumnBlock894, ahnhnaColumnBlock895,
  ahnhnaColumnBlock896, ahnhnaColumnBlock897, ahnhnaColumnBlock898, ahnhnaColumnBlock899,
  ahnhnaColumnBlock900, ahnhnaColumnBlock901, ahnhnaColumnBlock902, ahnhnaColumnBlock903,
  ahnhnaColumnBlock904, ahnhnaColumnBlock905, ahnhnaColumnBlock906, ahnhnaColumnBlock907,
  ahnhnaColumnBlock908, ahnhnaColumnBlock909, ahnhnaColumnBlock910, ahnhnaColumnBlock911,
  ahnhnaColumnBlock912, ahnhnaColumnBlock913, ahnhnaColumnBlock914, ahnhnaColumnBlock915,
  ahnhnaColumnBlock916, ahnhnaColumnBlock917, ahnhnaColumnBlock918, ahnhnaColumnBlock919
], rfl⟩

theorem ahnhnaColumnBundle22_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (880 + i.val)) (ahnhnaColumnBundle22.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock880_checked
  · exact ahnhnaColumnBlock881_checked
  · exact ahnhnaColumnBlock882_checked
  · exact ahnhnaColumnBlock883_checked
  · exact ahnhnaColumnBlock884_checked
  · exact ahnhnaColumnBlock885_checked
  · exact ahnhnaColumnBlock886_checked
  · exact ahnhnaColumnBlock887_checked
  · exact ahnhnaColumnBlock888_checked
  · exact ahnhnaColumnBlock889_checked
  · exact ahnhnaColumnBlock890_checked
  · exact ahnhnaColumnBlock891_checked
  · exact ahnhnaColumnBlock892_checked
  · exact ahnhnaColumnBlock893_checked
  · exact ahnhnaColumnBlock894_checked
  · exact ahnhnaColumnBlock895_checked
  · exact ahnhnaColumnBlock896_checked
  · exact ahnhnaColumnBlock897_checked
  · exact ahnhnaColumnBlock898_checked
  · exact ahnhnaColumnBlock899_checked
  · exact ahnhnaColumnBlock900_checked
  · exact ahnhnaColumnBlock901_checked
  · exact ahnhnaColumnBlock902_checked
  · exact ahnhnaColumnBlock903_checked
  · exact ahnhnaColumnBlock904_checked
  · exact ahnhnaColumnBlock905_checked
  · exact ahnhnaColumnBlock906_checked
  · exact ahnhnaColumnBlock907_checked
  · exact ahnhnaColumnBlock908_checked
  · exact ahnhnaColumnBlock909_checked
  · exact ahnhnaColumnBlock910_checked
  · exact ahnhnaColumnBlock911_checked
  · exact ahnhnaColumnBlock912_checked
  · exact ahnhnaColumnBlock913_checked
  · exact ahnhnaColumnBlock914_checked
  · exact ahnhnaColumnBlock915_checked
  · exact ahnhnaColumnBlock916_checked
  · exact ahnhnaColumnBlock917_checked
  · exact ahnhnaColumnBlock918_checked
  · exact ahnhnaColumnBlock919_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
