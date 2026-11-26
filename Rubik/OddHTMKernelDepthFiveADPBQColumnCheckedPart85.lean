module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart85
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions340 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock340 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock340 depthFiveADPBQColumnExceptions340

private theorem depthFiveADPBQColumnBlock340_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 340 depthFiveADMHQColumnBlock340 depthFiveADPBQColumnExceptions340 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock340_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 340 depthFiveADPBQColumnBlock340 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock340_checked depthFiveADPBQColumnBlock340_reuse

def depthFiveADPBQColumnExceptions341 : ADPBQColumnExceptions := [
  (32, [⟨0, 9025, 0, false, 9025⟩, ⟨1, 37327, 8, true, 5200⟩, ⟨2, 14073, 4, false, 6993⟩, ⟨5, 23883, 1, false, 5510⟩, ⟨7, 22456, 13, true, 5200⟩, ⟨8, 8517, 7, false, 6993⟩, ⟨9, 38299, 13, false, 5510⟩, ⟨10, 7062, 3, false, 5510⟩, ⟨11, 38819, 9, false, 6881⟩, ⟨12, 11201, 11, false, 6881⟩, ⟨13, 24087, 5, false, 6881⟩, ⟨14, 11382, 8, false, 5510⟩, ⟨15, 6881, 0, false, 6881⟩, ⟨19, 37327, 8, true, 5200⟩, ⟨21, 14073, 4, false, 6993⟩, ⟨23, 6899, 5, true, 6635⟩, ⟨24, 37327, 8, true, 5200⟩, ⟨52, 39513, 14, false, 6993⟩, ⟨64, 7047, 0, false, 7047⟩, ⟨80, 6707, 11, true, 6635⟩, ⟨89, 10959, 9, true, 6635⟩])
]

def depthFiveADPBQColumnBlock341 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock341 depthFiveADPBQColumnExceptions341

private theorem depthFiveADPBQColumnBlock341_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 341 depthFiveADMHQColumnBlock341 depthFiveADPBQColumnExceptions341 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock341_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 341 depthFiveADPBQColumnBlock341 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock341_checked depthFiveADPBQColumnBlock341_reuse

def depthFiveADPBQColumnExceptions342 : ADPBQColumnExceptions := [
  (59, [⟨0, 9063, 4, false, 8433⟩, ⟨1, 37359, 12, false, 6639⟩, ⟨2, 14127, 3, false, 9059⟩, ⟨3, 21947, 12, false, 7047⟩, ⟨4, 13499, 2, false, 6639⟩, ⟨5, 23961, 13, false, 6993⟩, ⟨6, 39759, 11, false, 9059⟩, ⟨7, 22547, 10, false, 8433⟩, ⟨8, 8483, 2, false, 7047⟩, ⟨9, 38340, 13, false, 6948⟩, ⟨10, 6988, 7, true, 5200⟩, ⟨12, 11279, 11, false, 6993⟩, ⟨13, 24033, 1, false, 6959⟩, ⟨14, 11308, 11, false, 6948⟩, ⟨15, 6959, 0, false, 6959⟩, ⟨18, 39022, 13, false, 5429⟩, ⟨22, 23961, 13, false, 6993⟩, ⟨28, 5437, 11, false, 5429⟩, ⟨42, 38868, 2, true, 5200⟩, ⟨52, 39567, 14, false, 6881⟩, ⟨62, 12107, 14, true, 6635⟩, ⟨79, 38879, 1, false, 6993⟩, ⟨87, 37293, 2, true, 6635⟩, ⟨92, 8321, 7, true, 6635⟩, ⟨103, 23438, 6, true, 903⟩]),
  (63, [⟨0, 9059, 0, false, 9059⟩, ⟨1, 37355, 8, false, 9059⟩, ⟨2, 14123, 4, false, 6639⟩, ⟨3, 21951, 10, false, 6639⟩, ⟨4, 13503, 4, false, 7047⟩, ⟨6, 39755, 12, false, 8433⟩, ⟨7, 22551, 10, false, 7047⟩, ⟨8, 8487, 2, false, 8433⟩, ⟨9, 38351, 13, false, 6959⟩, ⟨10, 6993, 0, false, 6993⟩, ⟨11, 38879, 1, false, 6993⟩, ⟨12, 11268, 15, true, 5200⟩, ⟨13, 24028, 1, false, 6948⟩, ⟨14, 11313, 11, false, 6959⟩, ⟨17, 9059, 0, false, 9059⟩, ⟨18, 39008, 1, false, 5429⟩, ⟨21, 14123, 4, false, 6639⟩, ⟨28, 5429, 0, false, 5429⟩, ⟨29, 23956, 10, true, 5200⟩, ⟨36, 23343, 4, true, 6635⟩, ⟨40, 38879, 1, false, 6993⟩, ⟨47, 11279, 11, false, 6993⟩, ⟨48, 22551, 10, false, 7047⟩, ⟨86, 8305, 9, false, 5429⟩, ⟨88, 22721, 15, true, 6635⟩, ⟨104, 13917, 10, true, 6635⟩, ⟨112, 13170, 12, false, 5357⟩])
]

def depthFiveADPBQColumnBlock342 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock342 depthFiveADPBQColumnExceptions342

private theorem depthFiveADPBQColumnBlock342_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 342 depthFiveADMHQColumnBlock342 depthFiveADPBQColumnExceptions342 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock342_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 342 depthFiveADPBQColumnBlock342 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock342_checked depthFiveADPBQColumnBlock342_reuse

def depthFiveADPBQColumnExceptions343 : ADPBQColumnExceptions := [
  (57, [⟨0, 9222, 15, false, 5510⟩, ⟨1, 37293, 2, true, 6635⟩, ⟨2, 13902, 3, false, 5429⟩, ⟨3, 22009, 10, false, 5510⟩, ⟨4, 13121, 2, false, 6881⟩, ⟨7, 22705, 5, false, 5429⟩, ⟨8, 8321, 7, true, 6635⟩, ⟨10, 6616, 0, false, 6616⟩, ⟨12, 10927, 3, false, 5171⟩, ⟨13, 24218, 4, false, 5191⟩, ⟨14, 10936, 11, false, 6616⟩, ⟨21, 13902, 3, false, 5429⟩, ⟨24, 37293, 2, true, 6635⟩, ⟨31, 5437, 11, false, 5429⟩, ⟨35, 8321, 7, true, 6635⟩, ⟨41, 11268, 15, true, 5200⟩, ⟨48, 22705, 5, false, 5429⟩, ⟨107, 35323, 12, true, 446⟩])
]

def depthFiveADPBQColumnBlock343 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock343 depthFiveADPBQColumnExceptions343

private theorem depthFiveADPBQColumnBlock343_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 343 depthFiveADMHQColumnBlock343 depthFiveADPBQColumnExceptions343 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock343_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 343 depthFiveADPBQColumnBlock343 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock343_checked depthFiveADPBQColumnBlock343_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
