module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart149
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions596 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock596 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock596 depthFiveADPBQColumnExceptions596

private theorem depthFiveADPBQColumnBlock596_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 596 depthFiveADMHQColumnBlock596 depthFiveADPBQColumnExceptions596 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock596_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 596 depthFiveADPBQColumnBlock596 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock596_checked depthFiveADPBQColumnBlock596_reuse

def depthFiveADPBQColumnExceptions597 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock597 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock597 depthFiveADPBQColumnExceptions597

private theorem depthFiveADPBQColumnBlock597_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 597 depthFiveADMHQColumnBlock597 depthFiveADPBQColumnExceptions597 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock597_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 597 depthFiveADPBQColumnBlock597 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock597_checked depthFiveADPBQColumnBlock597_reuse

def depthFiveADPBQColumnExceptions598 : ADPBQColumnExceptions := [
  (27, [⟨0, 11382, 8, false, 5510⟩, ⟨1, 23883, 1, false, 5510⟩, ⟨2, 7062, 3, false, 5510⟩, ⟨3, 38299, 13, false, 5510⟩, ⟨5, 8517, 7, false, 6993⟩, ⟨6, 24087, 5, false, 6881⟩, ⟨7, 38819, 9, false, 6881⟩, ⟨8, 11201, 11, false, 6881⟩, ⟨10, 22456, 13, true, 5200⟩, ⟨11, 14073, 4, false, 6993⟩, ⟨12, 37327, 8, true, 5200⟩, ⟨26, 11367, 0, true, 6635⟩, ⟨28, 24102, 6, false, 5429⟩, ⟨29, 8517, 7, false, 6993⟩, ⟨40, 14073, 4, false, 6993⟩, ⟨52, 7047, 0, false, 7047⟩, ⟨58, 7047, 0, false, 7047⟩, ⟨62, 38316, 2, false, 5429⟩, ⟨88, 6707, 11, true, 6635⟩, ⟨92, 24172, 10, false, 5429⟩])
]

def depthFiveADPBQColumnBlock598 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock598 depthFiveADPBQColumnExceptions598

private theorem depthFiveADPBQColumnBlock598_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 598 depthFiveADMHQColumnBlock598 depthFiveADPBQColumnExceptions598 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock598_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 598 depthFiveADPBQColumnBlock598 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock598_checked depthFiveADPBQColumnBlock598_reuse

def depthFiveADPBQColumnExceptions599 : ADPBQColumnExceptions := [
  (4, [⟨0, 11308, 11, false, 6948⟩, ⟨1, 23961, 13, false, 6993⟩, ⟨2, 6988, 7, true, 5200⟩, ⟨3, 38340, 13, false, 6948⟩, ⟨4, 6959, 0, false, 6959⟩, ⟨5, 8483, 2, false, 7047⟩, ⟨6, 24033, 1, false, 6959⟩, ⟨7, 38868, 2, true, 5200⟩, ⟨8, 11279, 11, false, 6993⟩, ⟨9, 9063, 4, false, 8433⟩, ⟨10, 22547, 10, false, 8433⟩, ⟨11, 14127, 3, false, 9059⟩, ⟨13, 13499, 2, false, 6639⟩, ⟨14, 21947, 12, false, 7047⟩, ⟨15, 39759, 11, false, 9059⟩, ⟨19, 23961, 13, false, 6993⟩, ⟨21, 6988, 7, true, 5200⟩, ⟨31, 38879, 1, false, 6993⟩, ⟨33, 39022, 13, false, 5429⟩, ⟨41, 23339, 12, true, 6635⟩, ⟨43, 22547, 10, false, 8433⟩, ⟨47, 39567, 14, false, 6881⟩, ⟨50, 23956, 10, true, 5200⟩, ⟨53, 12107, 14, true, 6635⟩, ⟨84, 22705, 5, false, 5429⟩]),
  (15, [⟨0, 11313, 11, false, 6959⟩, ⟨1, 23956, 10, true, 5200⟩, ⟨2, 6993, 0, false, 6993⟩, ⟨3, 38351, 13, false, 6959⟩, ⟨5, 8487, 2, false, 8433⟩, ⟨6, 24028, 1, false, 6948⟩, ⟨7, 38879, 1, false, 6993⟩, ⟨8, 11268, 15, true, 5200⟩, ⟨10, 22551, 10, false, 7047⟩, ⟨12, 37355, 8, false, 9059⟩, ⟨13, 13503, 4, false, 7047⟩, ⟨14, 21951, 10, false, 6639⟩, ⟨15, 39755, 12, false, 8433⟩, ⟨19, 23956, 10, true, 5200⟩, ⟨21, 6993, 0, false, 6993⟩, ⟨24, 23956, 10, true, 5200⟩, ⟨31, 38868, 2, true, 5200⟩, ⟨33, 39008, 1, false, 5429⟩, ⟨47, 39563, 6, false, 6881⟩, ⟨49, 12111, 6, true, 6635⟩, ⟨71, 23343, 4, true, 6635⟩, ⟨82, 37278, 8, false, 5429⟩])
]

def depthFiveADPBQColumnBlock599 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock599 depthFiveADPBQColumnExceptions599

private theorem depthFiveADPBQColumnBlock599_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 599 depthFiveADMHQColumnBlock599 depthFiveADPBQColumnExceptions599 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock599_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 599 depthFiveADPBQColumnBlock599 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock599_checked depthFiveADPBQColumnBlock599_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
