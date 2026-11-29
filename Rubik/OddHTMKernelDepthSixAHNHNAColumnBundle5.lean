module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart50
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart51
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart52
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart53
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart54
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart55
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart56
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart57
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart58
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart59
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle5 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock200, ahnhnaColumnBlock201, ahnhnaColumnBlock202, ahnhnaColumnBlock203,
  ahnhnaColumnBlock204, ahnhnaColumnBlock205, ahnhnaColumnBlock206, ahnhnaColumnBlock207,
  ahnhnaColumnBlock208, ahnhnaColumnBlock209, ahnhnaColumnBlock210, ahnhnaColumnBlock211,
  ahnhnaColumnBlock212, ahnhnaColumnBlock213, ahnhnaColumnBlock214, ahnhnaColumnBlock215,
  ahnhnaColumnBlock216, ahnhnaColumnBlock217, ahnhnaColumnBlock218, ahnhnaColumnBlock219,
  ahnhnaColumnBlock220, ahnhnaColumnBlock221, ahnhnaColumnBlock222, ahnhnaColumnBlock223,
  ahnhnaColumnBlock224, ahnhnaColumnBlock225, ahnhnaColumnBlock226, ahnhnaColumnBlock227,
  ahnhnaColumnBlock228, ahnhnaColumnBlock229, ahnhnaColumnBlock230, ahnhnaColumnBlock231,
  ahnhnaColumnBlock232, ahnhnaColumnBlock233, ahnhnaColumnBlock234, ahnhnaColumnBlock235,
  ahnhnaColumnBlock236, ahnhnaColumnBlock237, ahnhnaColumnBlock238, ahnhnaColumnBlock239
], rfl⟩

theorem ahnhnaColumnBundle5_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (200 + i.val)) (ahnhnaColumnBundle5.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock200_checked
  · exact ahnhnaColumnBlock201_checked
  · exact ahnhnaColumnBlock202_checked
  · exact ahnhnaColumnBlock203_checked
  · exact ahnhnaColumnBlock204_checked
  · exact ahnhnaColumnBlock205_checked
  · exact ahnhnaColumnBlock206_checked
  · exact ahnhnaColumnBlock207_checked
  · exact ahnhnaColumnBlock208_checked
  · exact ahnhnaColumnBlock209_checked
  · exact ahnhnaColumnBlock210_checked
  · exact ahnhnaColumnBlock211_checked
  · exact ahnhnaColumnBlock212_checked
  · exact ahnhnaColumnBlock213_checked
  · exact ahnhnaColumnBlock214_checked
  · exact ahnhnaColumnBlock215_checked
  · exact ahnhnaColumnBlock216_checked
  · exact ahnhnaColumnBlock217_checked
  · exact ahnhnaColumnBlock218_checked
  · exact ahnhnaColumnBlock219_checked
  · exact ahnhnaColumnBlock220_checked
  · exact ahnhnaColumnBlock221_checked
  · exact ahnhnaColumnBlock222_checked
  · exact ahnhnaColumnBlock223_checked
  · exact ahnhnaColumnBlock224_checked
  · exact ahnhnaColumnBlock225_checked
  · exact ahnhnaColumnBlock226_checked
  · exact ahnhnaColumnBlock227_checked
  · exact ahnhnaColumnBlock228_checked
  · exact ahnhnaColumnBlock229_checked
  · exact ahnhnaColumnBlock230_checked
  · exact ahnhnaColumnBlock231_checked
  · exact ahnhnaColumnBlock232_checked
  · exact ahnhnaColumnBlock233_checked
  · exact ahnhnaColumnBlock234_checked
  · exact ahnhnaColumnBlock235_checked
  · exact ahnhnaColumnBlock236_checked
  · exact ahnhnaColumnBlock237_checked
  · exact ahnhnaColumnBlock238_checked
  · exact ahnhnaColumnBlock239_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
