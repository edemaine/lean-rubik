module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart52
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions208 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock208 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock208 depthFiveADPBQColumnExceptions208

private theorem depthFiveADPBQColumnBlock208_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 208 depthFiveADMHQColumnBlock208 depthFiveADPBQColumnExceptions208 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock208_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 208 depthFiveADPBQColumnBlock208 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock208_checked depthFiveADPBQColumnBlock208_reuse

def depthFiveADPBQColumnExceptions209 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock209 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock209 depthFiveADPBQColumnExceptions209

private theorem depthFiveADPBQColumnBlock209_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 209 depthFiveADMHQColumnBlock209 depthFiveADPBQColumnExceptions209 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock209_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 209 depthFiveADPBQColumnBlock209 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock209_checked depthFiveADPBQColumnBlock209_reuse

def depthFiveADPBQColumnExceptions210 : ADPBQColumnExceptions := [
  (59, [⟨0, 39759, 11, false, 9059⟩, ⟨1, 14127, 3, false, 9059⟩, ⟨2, 37359, 12, false, 6639⟩, ⟨3, 13499, 2, false, 6639⟩, ⟨4, 21947, 12, false, 7047⟩, ⟨5, 38868, 2, true, 5200⟩, ⟨6, 9063, 4, false, 8433⟩, ⟨7, 8483, 2, false, 7047⟩, ⟨8, 22547, 10, false, 8433⟩, ⟨9, 24033, 1, false, 6959⟩, ⟨10, 11279, 11, false, 6993⟩, ⟨11, 23961, 13, false, 6993⟩, ⟨12, 6988, 7, true, 5200⟩, ⟨13, 38340, 13, false, 6948⟩, ⟨14, 6959, 0, false, 6959⟩, ⟨15, 11308, 11, false, 6948⟩, ⟨26, 5437, 11, false, 5429⟩, ⟨31, 23165, 4, false, 5510⟩, ⟨36, 12107, 14, true, 6635⟩, ⟨44, 23165, 4, false, 5510⟩, ⟨46, 22547, 10, false, 8433⟩, ⟨60, 6988, 7, true, 5200⟩, ⟨62, 23339, 12, true, 6635⟩, ⟨68, 23956, 10, true, 5200⟩, ⟨87, 22705, 5, false, 5429⟩])
]

def depthFiveADPBQColumnBlock210 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock210 depthFiveADPBQColumnExceptions210

private theorem depthFiveADPBQColumnBlock210_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 210 depthFiveADMHQColumnBlock210 depthFiveADPBQColumnExceptions210 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock210_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 210 depthFiveADPBQColumnBlock210 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock210_checked depthFiveADPBQColumnBlock210_reuse

def depthFiveADPBQColumnExceptions211 : ADPBQColumnExceptions := [
  (44, [⟨1, 14073, 4, false, 6993⟩, ⟨2, 37327, 8, true, 5200⟩, ⟨3, 13548, 12, false, 5171⟩, ⟨4, 21856, 10, false, 6616⟩, ⟨5, 38819, 9, false, 6881⟩, ⟨7, 8517, 7, false, 6993⟩, ⟨8, 22456, 13, true, 5200⟩, ⟨9, 24087, 5, false, 6881⟩, ⟨10, 11201, 11, false, 6881⟩, ⟨11, 23883, 1, false, 5510⟩, ⟨12, 7062, 3, false, 5510⟩, ⟨13, 38299, 13, false, 5510⟩, ⟨14, 6881, 0, false, 6881⟩, ⟨15, 11382, 8, false, 5510⟩, ⟨19, 14073, 4, false, 6993⟩, ⟨21, 37327, 8, true, 5200⟩, ⟨31, 23273, 10, false, 6993⟩, ⟨41, 38316, 2, false, 5429⟩, ⟨79, 7047, 0, false, 7047⟩, ⟨80, 24172, 10, false, 5429⟩, ⟨91, 38694, 14, false, 5429⟩])
]

def depthFiveADPBQColumnBlock211 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock211 depthFiveADPBQColumnExceptions211

private theorem depthFiveADPBQColumnBlock211_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 211 depthFiveADMHQColumnBlock211 depthFiveADPBQColumnExceptions211 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock211_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 211 depthFiveADPBQColumnBlock211 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock211_checked depthFiveADPBQColumnBlock211_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
