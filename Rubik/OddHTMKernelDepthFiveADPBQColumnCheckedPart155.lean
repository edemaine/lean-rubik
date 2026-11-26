module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart155
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions620 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock620 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock620 depthFiveADPBQColumnExceptions620

private theorem depthFiveADPBQColumnBlock620_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 620 depthFiveADMHQColumnBlock620 depthFiveADPBQColumnExceptions620 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock620_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 620 depthFiveADPBQColumnBlock620 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock620_checked depthFiveADPBQColumnBlock620_reuse

def depthFiveADPBQColumnExceptions621 : ADPBQColumnExceptions := [
  (15, [⟨0, 13499, 2, false, 6639⟩, ⟨1, 22547, 10, false, 8433⟩, ⟨2, 8483, 2, false, 7047⟩, ⟨3, 39759, 11, false, 9059⟩, ⟨4, 9063, 4, false, 8433⟩, ⟨5, 6988, 7, true, 5200⟩, ⟨6, 21947, 12, false, 7047⟩, ⟨8, 14127, 3, false, 9059⟩, ⟨9, 6959, 0, false, 6959⟩, ⟨10, 23961, 13, false, 6993⟩, ⟨11, 11279, 11, false, 6993⟩, ⟨12, 38868, 2, true, 5200⟩, ⟨14, 24033, 1, false, 6959⟩, ⟨15, 38340, 13, false, 6948⟩, ⟨18, 12107, 14, true, 6635⟩, ⟨19, 22547, 10, false, 8433⟩, ⟨20, 39022, 13, false, 5429⟩, ⟨22, 6988, 7, true, 5200⟩, ⟨29, 6988, 7, true, 5200⟩, ⟨31, 39567, 14, false, 6881⟩, ⟨38, 23339, 12, true, 6635⟩, ⟨64, 23956, 10, true, 5200⟩, ⟨92, 22705, 5, false, 5429⟩])
]

def depthFiveADPBQColumnBlock621 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock621 depthFiveADPBQColumnExceptions621

private theorem depthFiveADPBQColumnBlock621_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 621 depthFiveADMHQColumnBlock621 depthFiveADPBQColumnExceptions621 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock621_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 621 depthFiveADPBQColumnBlock621 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock621_checked depthFiveADPBQColumnBlock621_reuse

def depthFiveADPBQColumnExceptions622 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock622 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock622 depthFiveADPBQColumnExceptions622

private theorem depthFiveADPBQColumnBlock622_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 622 depthFiveADMHQColumnBlock622 depthFiveADPBQColumnExceptions622 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock622_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 622 depthFiveADPBQColumnBlock622 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock622_checked depthFiveADPBQColumnBlock622_reuse

def depthFiveADPBQColumnExceptions623 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock623 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock623 depthFiveADPBQColumnExceptions623

private theorem depthFiveADPBQColumnBlock623_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 623 depthFiveADMHQColumnBlock623 depthFiveADPBQColumnExceptions623 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock623_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 623 depthFiveADPBQColumnBlock623 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock623_checked depthFiveADPBQColumnBlock623_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
