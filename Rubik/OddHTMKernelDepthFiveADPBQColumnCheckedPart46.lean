module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart46
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions184 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock184 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock184 depthFiveADPBQColumnExceptions184

private theorem depthFiveADPBQColumnBlock184_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 184 depthFiveADMHQColumnBlock184 depthFiveADPBQColumnExceptions184 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock184_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 184 depthFiveADPBQColumnBlock184 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock184_checked depthFiveADPBQColumnBlock184_reuse

def depthFiveADPBQColumnExceptions185 : ADPBQColumnExceptions := [
  (47, [⟨0, 39513, 14, false, 6993⟩, ⟨2, 39030, 8, false, 9025⟩, ⟨3, 11887, 5, true, 5200⟩, ⟨4, 23273, 10, false, 6993⟩, ⟨5, 39294, 1, false, 9025⟩, ⟨6, 5608, 0, true, 5200⟩, ⟨7, 5455, 9, false, 5191⟩, ⟨9, 23609, 2, false, 6993⟩, ⟨11, 23572, 10, false, 5171⟩, ⟨12, 5191, 0, false, 5191⟩, ⟨13, 39335, 6, false, 6993⟩, ⟨14, 5272, 11, true, 5200⟩, ⟨23, 22161, 12, false, 6959⟩, ⟨25, 11887, 5, true, 5200⟩, ⟨26, 9148, 14, false, 6948⟩, ⟨30, 13199, 4, false, 6959⟩, ⟨36, 13199, 4, false, 6959⟩, ⟨51, 5455, 9, false, 5191⟩, ⟨52, 13828, 4, false, 6948⟩, ⟨56, 13798, 15, false, 6948⟩, ⟨60, 5191, 0, false, 5191⟩, ⟨68, 22833, 6, false, 6959⟩, ⟨98, 40238, 0, true, 6416⟩, ⟨101, 24053, 10, false, 5849⟩, ⟨103, 13446, 6, true, 202⟩, ⟨114, 28455, 1, false, 927⟩, ⟨117, 15015, 1, false, 999⟩, ⟨119, 19331, 3, true, 7124⟩]),
  (56, [⟨0, 39508, 6, false, 14068⟩, ⟨1, 12007, 8, false, 5200⟩, ⟨2, 39045, 2, true, 6993⟩, ⟨4, 23257, 2, false, 5263⟩, ⟨5, 39309, 10, true, 6993⟩, ⟨6, 5599, 8, false, 5263⟩, ⟨7, 5464, 11, false, 5200⟩, ⟨8, 23399, 4, true, 6993⟩, ⟨9, 23593, 10, false, 5263⟩, ⟨10, 11623, 3, false, 5200⟩, ⟨11, 23577, 12, true, 6993⟩, ⟨12, 5200, 0, false, 5200⟩, ⟨13, 39324, 1, false, 14068⟩, ⟨14, 5263, 0, false, 5263⟩, ⟨18, 9153, 11, true, 6993⟩, ⟨23, 22156, 10, false, 5200⟩, ⟨26, 9153, 11, true, 6993⟩, ⟨38, 40167, 8, true, 6993⟩, ⟨39, 13784, 6, false, 5200⟩, ⟨44, 22739, 5, true, 6993⟩, ⟨49, 8867, 3, true, 6993⟩, ⟨54, 8388, 15, false, 5200⟩, ⟨71, 40079, 0, true, 6993⟩, ⟨81, 22185, 6, true, 6993⟩, ⟨98, 40243, 12, false, 3405⟩, ⟨103, 13461, 15, false, 923⟩, ⟨107, 20221, 2, false, 754⟩, ⟨114, 28451, 1, false, 923⟩, ⟨117, 15011, 1, false, 995⟩])
]

def depthFiveADPBQColumnBlock185 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock185 depthFiveADPBQColumnExceptions185

private theorem depthFiveADPBQColumnBlock185_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 185 depthFiveADMHQColumnBlock185 depthFiveADPBQColumnExceptions185 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock185_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 185 depthFiveADPBQColumnBlock185 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock185_checked depthFiveADPBQColumnBlock185_reuse

def depthFiveADPBQColumnExceptions186 : ADPBQColumnExceptions := [
  (11, [⟨0, 39563, 6, false, 6881⟩, ⟨1, 12111, 6, true, 6635⟩, ⟨2, 39008, 1, false, 5429⟩, ⟨3, 11915, 4, false, 6881⟩, ⟨4, 23173, 12, false, 5510⟩, ⟨6, 5638, 14, false, 5510⟩, ⟨7, 5429, 0, false, 5429⟩, ⟨8, 23343, 4, true, 6635⟩, ⟨9, 23634, 2, false, 5191⟩, ⟨10, 11535, 3, false, 6616⟩, ⟨11, 23618, 10, false, 5191⟩, ⟨12, 5171, 0, false, 5171⟩, ⟨14, 5175, 11, false, 5171⟩, ⟨15, 11531, 8, false, 6616⟩, ⟨17, 39563, 6, false, 6881⟩, ⟨23, 22090, 14, true, 5200⟩, ⟨24, 12111, 6, true, 6635⟩, ⟨32, 39008, 1, false, 5429⟩, ⟨35, 23343, 4, true, 6635⟩, ⟨98, 40212, 1, false, 868⟩, ⟨117, 15040, 10, false, 11854⟩])
]

def depthFiveADPBQColumnBlock186 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock186 depthFiveADPBQColumnExceptions186

private theorem depthFiveADPBQColumnBlock186_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 186 depthFiveADMHQColumnBlock186 depthFiveADPBQColumnExceptions186 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock186_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 186 depthFiveADPBQColumnBlock186 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock186_checked depthFiveADPBQColumnBlock186_reuse

def depthFiveADPBQColumnExceptions187 : ADPBQColumnExceptions := [
  (23, [⟨0, 39597, 1, false, 6881⟩, ⟨1, 12035, 8, false, 6881⟩, ⟨2, 39093, 13, false, 6881⟩, ⟨3, 11991, 3, false, 6881⟩, ⟨4, 23209, 9, false, 5510⟩, ⟨5, 39335, 6, false, 6993⟩, ⟨6, 5554, 11, false, 5510⟩, ⟨8, 23305, 5, false, 5510⟩, ⟨10, 11551, 9, true, 5200⟩, ⟨11, 23609, 2, false, 6993⟩, ⟨12, 5272, 11, true, 5200⟩, ⟨14, 5191, 0, false, 5191⟩, ⟨18, 9203, 3, true, 6635⟩, ⟨24, 12035, 8, false, 6881⟩, ⟨29, 39335, 6, false, 6993⟩, ⟨40, 23609, 2, false, 6993⟩, ⟨54, 8343, 1, false, 7047⟩, ⟨58, 13883, 8, false, 6639⟩, ⟨88, 39831, 8, true, 6635⟩, ⟨92, 13465, 12, false, 5429⟩]),
  (48, [⟨1, 11887, 5, true, 5200⟩, ⟨2, 39513, 14, false, 6993⟩, ⟨5, 39597, 1, false, 6881⟩, ⟨7, 5608, 0, true, 5200⟩, ⟨8, 23273, 10, false, 6993⟩, ⟨9, 23305, 5, false, 5510⟩, ⟨10, 11991, 3, false, 6881⟩, ⟨11, 23209, 9, false, 5510⟩, ⟨12, 5554, 11, false, 5510⟩, ⟨13, 39093, 13, false, 6881⟩, ⟨14, 5510, 0, false, 5510⟩, ⟨15, 12035, 8, false, 6881⟩, ⟨19, 11887, 5, true, 5200⟩, ⟨21, 39513, 14, false, 6993⟩, ⟨32, 39513, 14, false, 6993⟩, ⟨33, 21875, 13, true, 6635⟩, ⟨39, 14157, 12, false, 9059⟩, ⟨47, 22475, 8, false, 7047⟩, ⟨82, 9203, 3, true, 6635⟩, ⟨93, 22057, 4, false, 5429⟩])
]

def depthFiveADPBQColumnBlock187 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock187 depthFiveADPBQColumnExceptions187

private theorem depthFiveADPBQColumnBlock187_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 187 depthFiveADMHQColumnBlock187 depthFiveADPBQColumnExceptions187 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock187_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 187 depthFiveADPBQColumnBlock187 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock187_checked depthFiveADPBQColumnBlock187_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
