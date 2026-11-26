module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart94
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions376 : ADPBQColumnExceptions := [
  (23, [⟨0, 6881, 0, false, 6881⟩, ⟨1, 38819, 9, false, 6881⟩, ⟨2, 11201, 11, false, 6881⟩, ⟨3, 24087, 5, false, 6881⟩, ⟨4, 11382, 8, false, 5510⟩, ⟨5, 22456, 13, true, 5200⟩, ⟨6, 38299, 13, false, 5510⟩, ⟨8, 7062, 3, false, 5510⟩, ⟨10, 8517, 7, false, 6993⟩, ⟨11, 37327, 8, true, 5200⟩, ⟨12, 14073, 4, false, 6993⟩, ⟨18, 38316, 2, false, 5429⟩, ⟨29, 22456, 13, true, 5200⟩, ⟨30, 24102, 6, false, 5429⟩, ⟨38, 6899, 5, true, 6635⟩, ⟨40, 37327, 8, true, 5200⟩, ⟨44, 7047, 0, false, 7047⟩, ⟨50, 11219, 9, false, 6639⟩, ⟨92, 6707, 11, true, 6635⟩, ⟨101, 35342, 2, true, 1348⟩])
]

def depthFiveADPBQColumnBlock376 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock376 depthFiveADPBQColumnExceptions376

private theorem depthFiveADPBQColumnBlock376_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 376 depthFiveADMHQColumnBlock376 depthFiveADPBQColumnExceptions376 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock376_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 376 depthFiveADPBQColumnBlock376 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock376_checked depthFiveADPBQColumnBlock376_reuse

def depthFiveADPBQColumnExceptions377 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock377 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock377 depthFiveADPBQColumnExceptions377

private theorem depthFiveADPBQColumnBlock377_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 377 depthFiveADMHQColumnBlock377 depthFiveADPBQColumnExceptions377 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock377_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 377 depthFiveADPBQColumnBlock377 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock377_checked depthFiveADPBQColumnBlock377_reuse

def depthFiveADPBQColumnExceptions378 : ADPBQColumnExceptions := [
  (26, [⟨1, 38682, 12, false, 5191⟩, ⟨2, 10927, 3, false, 5171⟩, ⟨3, 24218, 4, false, 5191⟩, ⟨4, 10936, 11, false, 6616⟩, ⟨5, 22705, 5, false, 5429⟩, ⟨6, 38666, 2, false, 9025⟩, ⟨7, 24234, 10, false, 9025⟩, ⟨9, 40197, 7, false, 6881⟩, ⟨10, 8321, 7, true, 6635⟩, ⟨11, 37293, 2, true, 6635⟩, ⟨12, 13902, 3, false, 5429⟩, ⟨13, 22009, 10, false, 5510⟩, ⟨14, 13121, 2, false, 6881⟩, ⟨15, 9222, 15, false, 5510⟩, ⟨19, 38682, 12, false, 5191⟩, ⟨22, 22705, 5, false, 5429⟩, ⟨29, 22705, 5, false, 5429⟩, ⟨42, 37293, 2, true, 6635⟩, ⟨60, 13902, 3, false, 5429⟩, ⟨67, 13902, 3, false, 5429⟩, ⟨101, 35899, 2, true, 41⟩]),
  (42, [⟨0, 6616, 0, false, 6616⟩, ⟨1, 38666, 2, false, 9025⟩, ⟨2, 10936, 11, false, 6616⟩, ⟨4, 10927, 3, false, 5171⟩, ⟨5, 22721, 15, true, 6635⟩, ⟨7, 24218, 4, false, 5191⟩, ⟨8, 6607, 8, false, 5171⟩, ⟨9, 40182, 7, false, 5510⟩, ⟨10, 8305, 9, false, 5429⟩, ⟨11, 37278, 8, false, 5429⟩, ⟨12, 13917, 10, true, 6635⟩, ⟨13, 22025, 10, false, 6881⟩, ⟨14, 13105, 2, false, 5510⟩, ⟨15, 9237, 15, false, 6881⟩, ⟨18, 38868, 2, true, 5200⟩, ⟨22, 22721, 15, true, 6635⟩, ⟨26, 38868, 2, true, 5200⟩, ⟨42, 37278, 8, false, 5429⟩, ⟨43, 8305, 9, false, 5429⟩, ⟨119, 10719, 2, false, 1145⟩])
]

def depthFiveADPBQColumnBlock378 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock378 depthFiveADPBQColumnExceptions378

private theorem depthFiveADPBQColumnBlock378_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 378 depthFiveADMHQColumnBlock378 depthFiveADPBQColumnExceptions378 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock378_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 378 depthFiveADPBQColumnBlock378 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock378_checked depthFiveADPBQColumnBlock378_reuse

def depthFiveADPBQColumnExceptions379 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock379 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock379 depthFiveADPBQColumnExceptions379

private theorem depthFiveADPBQColumnBlock379_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 379 depthFiveADMHQColumnBlock379 depthFiveADPBQColumnExceptions379 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock379_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 379 depthFiveADPBQColumnBlock379 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock379_checked depthFiveADPBQColumnBlock379_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
