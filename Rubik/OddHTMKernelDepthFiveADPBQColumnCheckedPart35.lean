module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart35
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions140 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock140 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock140 depthFiveADPBQColumnExceptions140

private theorem depthFiveADPBQColumnBlock140_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 140 depthFiveADMHQColumnBlock140 depthFiveADPBQColumnExceptions140 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock140_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 140 depthFiveADPBQColumnBlock140 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock140_checked depthFiveADPBQColumnBlock140_reuse

def depthFiveADPBQColumnExceptions141 : ADPBQColumnExceptions := [
  (1, [⟨1, 8517, 7, false, 6993⟩, ⟨2, 22456, 13, true, 5200⟩, ⟨4, 39727, 1, false, 5191⟩, ⟨6, 13548, 12, false, 5171⟩, ⟨7, 14073, 4, false, 6993⟩, ⟨8, 37327, 8, true, 5200⟩, ⟨9, 11382, 8, false, 5510⟩, ⟨10, 38819, 9, false, 6881⟩, ⟨11, 7062, 3, false, 5510⟩, ⟨12, 23883, 1, false, 5510⟩, ⟨13, 6881, 0, false, 6881⟩, ⟨14, 38299, 13, false, 5510⟩, ⟨15, 24087, 5, false, 6881⟩, ⟨19, 8517, 7, false, 6993⟩, ⟨21, 22456, 13, true, 5200⟩, ⟨23, 11367, 0, true, 6635⟩, ⟨39, 38801, 2, false, 9059⟩, ⟨41, 6899, 5, true, 6635⟩, ⟨47, 7047, 0, false, 7047⟩, ⟨56, 38801, 2, false, 9059⟩, ⟨59, 24102, 6, false, 5429⟩, ⟨81, 38694, 14, false, 5429⟩, ⟨82, 10959, 9, true, 6635⟩]),
  (35, [⟨0, 21951, 10, false, 6639⟩, ⟨1, 8487, 2, false, 8433⟩, ⟨2, 22551, 10, false, 7047⟩, ⟨3, 9059, 0, false, 9059⟩, ⟨4, 39755, 12, false, 8433⟩, ⟨5, 11268, 15, true, 5200⟩, ⟨6, 13503, 4, false, 7047⟩, ⟨7, 14123, 4, false, 6639⟩, ⟨8, 37355, 8, false, 9059⟩, ⟨9, 11313, 11, false, 6959⟩, ⟨10, 38879, 1, false, 6993⟩, ⟨11, 6993, 0, false, 6993⟩, ⟨12, 23956, 10, true, 5200⟩, ⟨13, 6948, 0, false, 6948⟩, ⟨14, 38351, 13, false, 6959⟩, ⟨15, 24028, 1, false, 6948⟩, ⟨16, 9059, 0, false, 9059⟩, ⟨18, 23343, 4, true, 6635⟩, ⟨20, 5429, 0, false, 5429⟩, ⟨21, 22551, 10, false, 7047⟩, ⟨24, 8487, 2, false, 8433⟩, ⟨28, 12111, 6, true, 6635⟩, ⟨40, 6993, 0, false, 6993⟩, ⟨44, 11915, 4, false, 6881⟩, ⟨72, 11279, 11, false, 6993⟩, ⟨88, 13917, 10, true, 6635⟩, ⟨92, 37278, 8, false, 5429⟩, ⟨104, 22721, 15, true, 6635⟩, ⟨107, 28839, 7, false, 3569⟩]),
  (39, [⟨0, 21947, 12, false, 7047⟩, ⟨1, 8483, 2, false, 7047⟩, ⟨2, 22547, 10, false, 8433⟩, ⟨3, 9063, 4, false, 8433⟩, ⟨4, 39759, 11, false, 9059⟩, ⟨5, 11279, 11, false, 6993⟩, ⟨6, 13499, 2, false, 6639⟩, ⟨7, 14127, 3, false, 9059⟩, ⟨8, 37359, 12, false, 6639⟩, ⟨9, 11308, 11, false, 6948⟩, ⟨10, 38868, 2, true, 5200⟩, ⟨12, 23961, 13, false, 6993⟩, ⟨13, 6959, 0, false, 6959⟩, ⟨14, 38340, 13, false, 6948⟩, ⟨15, 24033, 1, false, 6959⟩, ⟨18, 23339, 12, true, 6635⟩, ⟨19, 8483, 2, false, 7047⟩, ⟨20, 5437, 11, false, 5429⟩, ⟨21, 22547, 10, false, 8433⟩, ⟨26, 23339, 12, true, 6635⟩, ⟨27, 39759, 11, false, 9059⟩, ⟨32, 22547, 10, false, 8433⟩, ⟨38, 12107, 14, true, 6635⟩, ⟨39, 38879, 1, false, 6993⟩, ⟨42, 6988, 7, true, 5200⟩, ⟨44, 11919, 12, false, 6881⟩, ⟨86, 37293, 2, true, 6635⟩, ⟨92, 37293, 2, true, 6635⟩, ⟨109, 22705, 5, false, 5429⟩])
]

def depthFiveADPBQColumnBlock141 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock141 depthFiveADPBQColumnExceptions141

private theorem depthFiveADPBQColumnBlock141_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 141 depthFiveADMHQColumnBlock141 depthFiveADPBQColumnExceptions141 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock141_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 141 depthFiveADPBQColumnBlock141 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock141_checked depthFiveADPBQColumnBlock141_reuse

def depthFiveADPBQColumnExceptions142 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock142 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock142 depthFiveADPBQColumnExceptions142

private theorem depthFiveADPBQColumnBlock142_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 142 depthFiveADMHQColumnBlock142 depthFiveADPBQColumnExceptions142 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock142_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 142 depthFiveADPBQColumnBlock142 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock142_checked depthFiveADPBQColumnBlock142_reuse

def depthFiveADPBQColumnExceptions143 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock143 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock143 depthFiveADPBQColumnExceptions143

private theorem depthFiveADPBQColumnBlock143_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 143 depthFiveADMHQColumnBlock143 depthFiveADPBQColumnExceptions143 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock143_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 143 depthFiveADPBQColumnBlock143 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock143_checked depthFiveADPBQColumnBlock143_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
