module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart45
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions180 : ADPBQColumnExceptions := [
  (11, [⟨1, 11535, 3, false, 6616⟩, ⟨3, 11531, 8, false, 6616⟩, ⟨4, 23634, 2, false, 5191⟩, ⟨5, 39008, 1, false, 5429⟩, ⟨6, 5175, 11, false, 5171⟩, ⟨7, 5171, 0, false, 5171⟩, ⟨9, 23173, 12, false, 5510⟩, ⟨10, 12111, 6, true, 6635⟩, ⟨11, 23343, 4, true, 6635⟩, ⟨12, 5429, 0, false, 5429⟩, ⟨13, 39563, 6, false, 6881⟩, ⟨14, 5638, 14, false, 5510⟩, ⟨15, 11915, 4, false, 6881⟩, ⟨22, 39008, 1, false, 5429⟩, ⟨29, 39008, 1, false, 5429⟩, ⟨40, 23343, 4, true, 6635⟩, ⟨42, 23343, 4, true, 6635⟩, ⟨45, 12111, 6, true, 6635⟩, ⟨107, 20449, 2, false, 824⟩]),
  (31, [⟨0, 39335, 6, false, 6993⟩, ⟨1, 11632, 12, false, 6616⟩, ⟨3, 11551, 9, true, 5200⟩, ⟨4, 23609, 2, false, 6993⟩, ⟨5, 39030, 8, false, 9025⟩, ⟨6, 5272, 11, true, 5200⟩, ⟨7, 5191, 0, false, 5191⟩, ⟨9, 23273, 10, false, 6993⟩, ⟨10, 12016, 4, false, 6616⟩, ⟨11, 23388, 2, false, 5171⟩, ⟨12, 5455, 9, false, 5191⟩, ⟨13, 39513, 14, false, 6993⟩, ⟨14, 5608, 0, true, 5200⟩, ⟨15, 11887, 5, true, 5200⟩, ⟨20, 22161, 12, false, 6959⟩, ⟨23, 21973, 10, false, 6948⟩, ⟨25, 11551, 9, true, 5200⟩, ⟨44, 22833, 6, false, 6959⟩, ⟨60, 5455, 9, false, 5191⟩, ⟨66, 5608, 0, true, 5200⟩, ⟨101, 23857, 12, true, 918⟩, ⟨103, 13358, 6, true, 905⟩, ⟨107, 20497, 12, true, 202⟩, ⟨112, 8040, 5, false, 79⟩, ⟨114, 28591, 14, true, 7659⟩, ⟨115, 37340, 1, false, 11564⟩, ⟨117, 14926, 7, false, 5849⟩, ⟨120, 24163, 4, true, 9747⟩]),
  (40, [⟨1, 11623, 3, false, 5200⟩, ⟨2, 39309, 10, true, 6993⟩, ⟨4, 23593, 10, false, 5263⟩, ⟨5, 39045, 2, true, 6993⟩, ⟨6, 5263, 0, false, 5263⟩, ⟨7, 5200, 0, false, 5200⟩, ⟨8, 23577, 12, true, 6993⟩, ⟨9, 23257, 2, false, 5263⟩, ⟨11, 23399, 4, true, 6993⟩, ⟨12, 5464, 11, false, 5200⟩, ⟨13, 39508, 6, false, 14068⟩, ⟨14, 5599, 8, false, 5263⟩, ⟨20, 22156, 10, false, 5200⟩, ⟨22, 39045, 2, true, 6993⟩, ⟨23, 21965, 4, false, 5200⟩, ⟨26, 8867, 3, true, 6993⟩, ⟨28, 40079, 0, true, 6993⟩, ⟨36, 12997, 12, false, 5200⟩, ⟨47, 22739, 5, true, 6993⟩, ⟨49, 9153, 11, true, 6993⟩, ⟨52, 13784, 6, false, 5200⟩, ⟨53, 9153, 11, true, 6993⟩, ⟨62, 22156, 10, false, 5200⟩, ⟨71, 40167, 8, true, 6993⟩, ⟨95, 9041, 15, true, 6993⟩, ⟨98, 40092, 12, true, 1093⟩, ⟨103, 13363, 5, true, 6229⟩, ⟨107, 20513, 2, false, 923⟩, ⟨114, 28600, 14, true, 6229⟩, ⟨117, 14912, 14, true, 6932⟩, ⟨119, 19142, 6, false, 3405⟩])
]

def depthFiveADPBQColumnBlock180 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock180 depthFiveADPBQColumnExceptions180

private theorem depthFiveADPBQColumnBlock180_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 180 depthFiveADMHQColumnBlock180 depthFiveADPBQColumnExceptions180 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock180_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 180 depthFiveADPBQColumnBlock180 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock180_checked depthFiveADPBQColumnBlock180_reuse

def depthFiveADPBQColumnExceptions181 : ADPBQColumnExceptions := [
  (48, [⟨1, 11551, 9, true, 5200⟩, ⟨2, 39335, 6, false, 6993⟩, ⟨3, 11632, 12, false, 6616⟩, ⟨5, 39093, 13, false, 6881⟩, ⟨6, 5191, 0, false, 5191⟩, ⟨7, 5272, 11, true, 5200⟩, ⟨8, 23609, 2, false, 6993⟩, ⟨9, 23209, 9, false, 5510⟩, ⟨10, 12035, 8, false, 6881⟩, ⟨11, 23305, 5, false, 5510⟩, ⟨14, 5554, 11, false, 5510⟩, ⟨15, 11991, 3, false, 6881⟩, ⟨19, 11551, 9, true, 5200⟩, ⟨21, 39335, 6, false, 6993⟩, ⟨23, 22057, 4, false, 5429⟩, ⟨24, 11551, 9, true, 5200⟩, ⟨39, 13883, 8, false, 6639⟩, ⟨41, 40108, 7, false, 5429⟩, ⟨45, 12035, 8, false, 6881⟩, ⟨79, 8343, 1, false, 7047⟩, ⟨82, 9108, 15, false, 5429⟩, ⟨93, 21875, 13, true, 6635⟩])
]

def depthFiveADPBQColumnBlock181 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock181 depthFiveADPBQColumnExceptions181

private theorem depthFiveADPBQColumnBlock181_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 181 depthFiveADMHQColumnBlock181 depthFiveADPBQColumnExceptions181 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock181_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 181 depthFiveADPBQColumnBlock181 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock181_checked depthFiveADPBQColumnBlock181_reuse

def depthFiveADPBQColumnExceptions182 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock182 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock182 depthFiveADPBQColumnExceptions182

private theorem depthFiveADPBQColumnBlock182_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 182 depthFiveADMHQColumnBlock182 depthFiveADPBQColumnExceptions182 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock182_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 182 depthFiveADPBQColumnBlock182 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock182_checked depthFiveADPBQColumnBlock182_reuse

def depthFiveADPBQColumnExceptions183 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock183 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock183 depthFiveADPBQColumnExceptions183

private theorem depthFiveADPBQColumnBlock183_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 183 depthFiveADMHQColumnBlock183 depthFiveADPBQColumnExceptions183 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock183_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 183 depthFiveADPBQColumnBlock183 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock183_checked depthFiveADPBQColumnBlock183_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
