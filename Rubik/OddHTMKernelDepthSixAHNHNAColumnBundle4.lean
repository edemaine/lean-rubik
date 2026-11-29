module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart40
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart41
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart42
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart43
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart44
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart45
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart46
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart47
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart48
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle4 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock160, ahnhnaColumnBlock161, ahnhnaColumnBlock162, ahnhnaColumnBlock163,
  ahnhnaColumnBlock164, ahnhnaColumnBlock165, ahnhnaColumnBlock166, ahnhnaColumnBlock167,
  ahnhnaColumnBlock168, ahnhnaColumnBlock169, ahnhnaColumnBlock170, ahnhnaColumnBlock171,
  ahnhnaColumnBlock172, ahnhnaColumnBlock173, ahnhnaColumnBlock174, ahnhnaColumnBlock175,
  ahnhnaColumnBlock176, ahnhnaColumnBlock177, ahnhnaColumnBlock178, ahnhnaColumnBlock179,
  ahnhnaColumnBlock180, ahnhnaColumnBlock181, ahnhnaColumnBlock182, ahnhnaColumnBlock183,
  ahnhnaColumnBlock184, ahnhnaColumnBlock185, ahnhnaColumnBlock186, ahnhnaColumnBlock187,
  ahnhnaColumnBlock188, ahnhnaColumnBlock189, ahnhnaColumnBlock190, ahnhnaColumnBlock191,
  ahnhnaColumnBlock192, ahnhnaColumnBlock193, ahnhnaColumnBlock194, ahnhnaColumnBlock195,
  ahnhnaColumnBlock196, ahnhnaColumnBlock197, ahnhnaColumnBlock198, ahnhnaColumnBlock199
], rfl⟩

theorem ahnhnaColumnBundle4_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (160 + i.val)) (ahnhnaColumnBundle4.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock160_checked
  · exact ahnhnaColumnBlock161_checked
  · exact ahnhnaColumnBlock162_checked
  · exact ahnhnaColumnBlock163_checked
  · exact ahnhnaColumnBlock164_checked
  · exact ahnhnaColumnBlock165_checked
  · exact ahnhnaColumnBlock166_checked
  · exact ahnhnaColumnBlock167_checked
  · exact ahnhnaColumnBlock168_checked
  · exact ahnhnaColumnBlock169_checked
  · exact ahnhnaColumnBlock170_checked
  · exact ahnhnaColumnBlock171_checked
  · exact ahnhnaColumnBlock172_checked
  · exact ahnhnaColumnBlock173_checked
  · exact ahnhnaColumnBlock174_checked
  · exact ahnhnaColumnBlock175_checked
  · exact ahnhnaColumnBlock176_checked
  · exact ahnhnaColumnBlock177_checked
  · exact ahnhnaColumnBlock178_checked
  · exact ahnhnaColumnBlock179_checked
  · exact ahnhnaColumnBlock180_checked
  · exact ahnhnaColumnBlock181_checked
  · exact ahnhnaColumnBlock182_checked
  · exact ahnhnaColumnBlock183_checked
  · exact ahnhnaColumnBlock184_checked
  · exact ahnhnaColumnBlock185_checked
  · exact ahnhnaColumnBlock186_checked
  · exact ahnhnaColumnBlock187_checked
  · exact ahnhnaColumnBlock188_checked
  · exact ahnhnaColumnBlock189_checked
  · exact ahnhnaColumnBlock190_checked
  · exact ahnhnaColumnBlock191_checked
  · exact ahnhnaColumnBlock192_checked
  · exact ahnhnaColumnBlock193_checked
  · exact ahnhnaColumnBlock194_checked
  · exact ahnhnaColumnBlock195_checked
  · exact ahnhnaColumnBlock196_checked
  · exact ahnhnaColumnBlock197_checked
  · exact ahnhnaColumnBlock198_checked
  · exact ahnhnaColumnBlock199_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
