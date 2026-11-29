module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart90
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart91
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart92
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart93
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart94
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart95
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart96
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart97
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart98
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart99
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle9 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock360, ahnhnaColumnBlock361, ahnhnaColumnBlock362, ahnhnaColumnBlock363,
  ahnhnaColumnBlock364, ahnhnaColumnBlock365, ahnhnaColumnBlock366, ahnhnaColumnBlock367,
  ahnhnaColumnBlock368, ahnhnaColumnBlock369, ahnhnaColumnBlock370, ahnhnaColumnBlock371,
  ahnhnaColumnBlock372, ahnhnaColumnBlock373, ahnhnaColumnBlock374, ahnhnaColumnBlock375,
  ahnhnaColumnBlock376, ahnhnaColumnBlock377, ahnhnaColumnBlock378, ahnhnaColumnBlock379,
  ahnhnaColumnBlock380, ahnhnaColumnBlock381, ahnhnaColumnBlock382, ahnhnaColumnBlock383,
  ahnhnaColumnBlock384, ahnhnaColumnBlock385, ahnhnaColumnBlock386, ahnhnaColumnBlock387,
  ahnhnaColumnBlock388, ahnhnaColumnBlock389, ahnhnaColumnBlock390, ahnhnaColumnBlock391,
  ahnhnaColumnBlock392, ahnhnaColumnBlock393, ahnhnaColumnBlock394, ahnhnaColumnBlock395,
  ahnhnaColumnBlock396, ahnhnaColumnBlock397, ahnhnaColumnBlock398, ahnhnaColumnBlock399
], rfl⟩

theorem ahnhnaColumnBundle9_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (360 + i.val)) (ahnhnaColumnBundle9.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock360_checked
  · exact ahnhnaColumnBlock361_checked
  · exact ahnhnaColumnBlock362_checked
  · exact ahnhnaColumnBlock363_checked
  · exact ahnhnaColumnBlock364_checked
  · exact ahnhnaColumnBlock365_checked
  · exact ahnhnaColumnBlock366_checked
  · exact ahnhnaColumnBlock367_checked
  · exact ahnhnaColumnBlock368_checked
  · exact ahnhnaColumnBlock369_checked
  · exact ahnhnaColumnBlock370_checked
  · exact ahnhnaColumnBlock371_checked
  · exact ahnhnaColumnBlock372_checked
  · exact ahnhnaColumnBlock373_checked
  · exact ahnhnaColumnBlock374_checked
  · exact ahnhnaColumnBlock375_checked
  · exact ahnhnaColumnBlock376_checked
  · exact ahnhnaColumnBlock377_checked
  · exact ahnhnaColumnBlock378_checked
  · exact ahnhnaColumnBlock379_checked
  · exact ahnhnaColumnBlock380_checked
  · exact ahnhnaColumnBlock381_checked
  · exact ahnhnaColumnBlock382_checked
  · exact ahnhnaColumnBlock383_checked
  · exact ahnhnaColumnBlock384_checked
  · exact ahnhnaColumnBlock385_checked
  · exact ahnhnaColumnBlock386_checked
  · exact ahnhnaColumnBlock387_checked
  · exact ahnhnaColumnBlock388_checked
  · exact ahnhnaColumnBlock389_checked
  · exact ahnhnaColumnBlock390_checked
  · exact ahnhnaColumnBlock391_checked
  · exact ahnhnaColumnBlock392_checked
  · exact ahnhnaColumnBlock393_checked
  · exact ahnhnaColumnBlock394_checked
  · exact ahnhnaColumnBlock395_checked
  · exact ahnhnaColumnBlock396_checked
  · exact ahnhnaColumnBlock397_checked
  · exact ahnhnaColumnBlock398_checked
  · exact ahnhnaColumnBlock399_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
