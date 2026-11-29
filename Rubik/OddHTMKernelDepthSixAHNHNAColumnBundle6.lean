module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart60
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart61
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart62
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart63
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart64
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart65
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart66
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart67
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart68
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart69
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle6 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock240, ahnhnaColumnBlock241, ahnhnaColumnBlock242, ahnhnaColumnBlock243,
  ahnhnaColumnBlock244, ahnhnaColumnBlock245, ahnhnaColumnBlock246, ahnhnaColumnBlock247,
  ahnhnaColumnBlock248, ahnhnaColumnBlock249, ahnhnaColumnBlock250, ahnhnaColumnBlock251,
  ahnhnaColumnBlock252, ahnhnaColumnBlock253, ahnhnaColumnBlock254, ahnhnaColumnBlock255,
  ahnhnaColumnBlock256, ahnhnaColumnBlock257, ahnhnaColumnBlock258, ahnhnaColumnBlock259,
  ahnhnaColumnBlock260, ahnhnaColumnBlock261, ahnhnaColumnBlock262, ahnhnaColumnBlock263,
  ahnhnaColumnBlock264, ahnhnaColumnBlock265, ahnhnaColumnBlock266, ahnhnaColumnBlock267,
  ahnhnaColumnBlock268, ahnhnaColumnBlock269, ahnhnaColumnBlock270, ahnhnaColumnBlock271,
  ahnhnaColumnBlock272, ahnhnaColumnBlock273, ahnhnaColumnBlock274, ahnhnaColumnBlock275,
  ahnhnaColumnBlock276, ahnhnaColumnBlock277, ahnhnaColumnBlock278, ahnhnaColumnBlock279
], rfl⟩

theorem ahnhnaColumnBundle6_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (240 + i.val)) (ahnhnaColumnBundle6.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock240_checked
  · exact ahnhnaColumnBlock241_checked
  · exact ahnhnaColumnBlock242_checked
  · exact ahnhnaColumnBlock243_checked
  · exact ahnhnaColumnBlock244_checked
  · exact ahnhnaColumnBlock245_checked
  · exact ahnhnaColumnBlock246_checked
  · exact ahnhnaColumnBlock247_checked
  · exact ahnhnaColumnBlock248_checked
  · exact ahnhnaColumnBlock249_checked
  · exact ahnhnaColumnBlock250_checked
  · exact ahnhnaColumnBlock251_checked
  · exact ahnhnaColumnBlock252_checked
  · exact ahnhnaColumnBlock253_checked
  · exact ahnhnaColumnBlock254_checked
  · exact ahnhnaColumnBlock255_checked
  · exact ahnhnaColumnBlock256_checked
  · exact ahnhnaColumnBlock257_checked
  · exact ahnhnaColumnBlock258_checked
  · exact ahnhnaColumnBlock259_checked
  · exact ahnhnaColumnBlock260_checked
  · exact ahnhnaColumnBlock261_checked
  · exact ahnhnaColumnBlock262_checked
  · exact ahnhnaColumnBlock263_checked
  · exact ahnhnaColumnBlock264_checked
  · exact ahnhnaColumnBlock265_checked
  · exact ahnhnaColumnBlock266_checked
  · exact ahnhnaColumnBlock267_checked
  · exact ahnhnaColumnBlock268_checked
  · exact ahnhnaColumnBlock269_checked
  · exact ahnhnaColumnBlock270_checked
  · exact ahnhnaColumnBlock271_checked
  · exact ahnhnaColumnBlock272_checked
  · exact ahnhnaColumnBlock273_checked
  · exact ahnhnaColumnBlock274_checked
  · exact ahnhnaColumnBlock275_checked
  · exact ahnhnaColumnBlock276_checked
  · exact ahnhnaColumnBlock277_checked
  · exact ahnhnaColumnBlock278_checked
  · exact ahnhnaColumnBlock279_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
