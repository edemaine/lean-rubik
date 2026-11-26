module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart90
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions360 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock360 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock360 depthFiveADPBQColumnExceptions360

private theorem depthFiveADPBQColumnBlock360_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 360 depthFiveADMHQColumnBlock360 depthFiveADPBQColumnExceptions360 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock360_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 360 depthFiveADPBQColumnBlock360 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock360_checked depthFiveADPBQColumnBlock360_reuse

def depthFiveADPBQColumnExceptions361 : ADPBQColumnExceptions := [
  (61, [⟨0, 5624, 6, false, 5510⟩, ⟨1, 39022, 13, false, 5429⟩, ⟨2, 12107, 14, true, 6635⟩, ⟨3, 23165, 4, false, 5510⟩, ⟨6, 39567, 14, false, 6881⟩, ⟨7, 23339, 12, true, 6635⟩, ⟨8, 5437, 11, false, 5429⟩, ⟨9, 39266, 12, false, 9025⟩, ⟨10, 5175, 11, false, 5171⟩, ⟨12, 11531, 8, false, 6616⟩, ⟨13, 23618, 10, false, 5191⟩, ⟨14, 11535, 3, false, 6616⟩, ⟨15, 5171, 0, false, 5171⟩, ⟨19, 39022, 13, false, 5429⟩, ⟨21, 12107, 14, true, 6635⟩, ⟨24, 39022, 13, false, 5429⟩, ⟨35, 5437, 11, false, 5429⟩, ⟨44, 8321, 7, true, 6635⟩, ⟨119, 14886, 15, false, 824⟩])
]

def depthFiveADPBQColumnBlock361 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock361 depthFiveADPBQColumnExceptions361

private theorem depthFiveADPBQColumnBlock361_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 361 depthFiveADMHQColumnBlock361 depthFiveADPBQColumnExceptions361 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock361_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 361 depthFiveADPBQColumnBlock361 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock361_checked depthFiveADPBQColumnBlock361_reuse

def depthFiveADPBQColumnExceptions362 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock362 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock362 depthFiveADPBQColumnExceptions362

private theorem depthFiveADPBQColumnBlock362_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 362 depthFiveADMHQColumnBlock362 depthFiveADPBQColumnExceptions362 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock362_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 362 depthFiveADPBQColumnBlock362 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock362_checked depthFiveADPBQColumnBlock362_reuse

def depthFiveADPBQColumnExceptions363 : ADPBQColumnExceptions := [
  (25, [⟨1, 39045, 2, true, 6993⟩, ⟨2, 12007, 8, false, 5200⟩, ⟨3, 23257, 2, false, 5263⟩, ⟨4, 11896, 2, false, 11560⟩, ⟨5, 23577, 12, true, 6993⟩, ⟨7, 23399, 4, true, 6993⟩, ⟨8, 5464, 11, false, 5200⟩, ⟨10, 5200, 0, false, 5200⟩, ⟨11, 39309, 10, true, 6993⟩, ⟨12, 11623, 3, false, 5200⟩, ⟨13, 23593, 10, false, 5263⟩, ⟨15, 5263, 0, false, 5263⟩, ⟨18, 40167, 8, true, 6993⟩, ⟨19, 39045, 2, true, 6993⟩, ⟨20, 13188, 2, false, 5200⟩, ⟨26, 40167, 8, true, 6993⟩, ⟨30, 21965, 4, false, 5200⟩, ⟨31, 8388, 15, false, 5200⟩, ⟨33, 8867, 3, true, 6993⟩, ⟨39, 22828, 7, false, 5200⟩, ⟨41, 12997, 12, false, 5200⟩, ⟨47, 13784, 6, false, 5200⟩, ⟨54, 22739, 5, true, 6993⟩, ⟨55, 23593, 10, false, 5263⟩, ⟨57, 39508, 6, false, 14068⟩, ⟨63, 40079, 0, true, 6993⟩, ⟨80, 8776, 13, false, 5200⟩, ⟨98, 15303, 11, false, 995⟩, ⟨101, 40092, 12, true, 1093⟩, ⟨107, 36019, 1, false, 754⟩, ⟨111, 21847, 5, false, 5200⟩, ⟨114, 20513, 2, false, 923⟩, ⟨117, 20799, 2, false, 995⟩]),
  (41, [⟨0, 5608, 0, true, 5200⟩, ⟨2, 12016, 4, false, 6616⟩, ⟨3, 23273, 10, false, 6993⟩, ⟨6, 39513, 14, false, 6993⟩, ⟨8, 5455, 9, false, 5191⟩, ⟨9, 39335, 6, false, 6993⟩, ⟨10, 5191, 0, false, 5191⟩, ⟨11, 39294, 1, false, 9025⟩, ⟨12, 11632, 12, false, 6616⟩, ⟨13, 23609, 2, false, 6993⟩, ⟨14, 11551, 9, true, 5200⟩, ⟨15, 5272, 11, true, 5200⟩, ⟨16, 23273, 10, false, 6993⟩, ⟨30, 21973, 10, false, 6948⟩, ⟨33, 8871, 15, false, 6959⟩, ⟨38, 9148, 14, false, 6948⟩, ⟨50, 13828, 4, false, 6948⟩, ⟨66, 11551, 9, true, 5200⟩, ⟨98, 15299, 11, false, 999⟩, ⟨101, 40103, 15, false, 2747⟩, ⟨103, 24163, 4, true, 9747⟩, ⟨112, 12695, 12, false, 7409⟩, ⟨114, 20497, 12, true, 202⟩, ⟨115, 5932, 8, false, 1473⟩, ⟨117, 20795, 11, true, 1355⟩]),
  (55, [⟨0, 5477, 8, false, 2023⟩, ⟨2, 11956, 4, false, 1840⟩, ⟨3, 23287, 1, false, 2023⟩, ⟨4, 12071, 3, false, 6161⟩, ⟨5, 23249, 10, false, 6275⟩, ⟨6, 39117, 13, false, 6161⟩, ⟨7, 23185, 2, false, 5384⟩, ⟨8, 5590, 11, false, 5384⟩, ⟨10, 5541, 15, false, 1954⟩, ⟨11, 39543, 6, false, 6275⟩, ⟨12, 11929, 4, false, 1954⟩, ⟨14, 12093, 7, false, 6659⟩, ⟨15, 5401, 4, false, 3384⟩, ⟨22, 23249, 10, false, 6275⟩, ⟨45, 5541, 15, false, 1954⟩, ⟨117, 20757, 2, true, 1871⟩])
]

def depthFiveADPBQColumnBlock363 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock363 depthFiveADPBQColumnExceptions363

private theorem depthFiveADPBQColumnBlock363_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 363 depthFiveADMHQColumnBlock363 depthFiveADPBQColumnExceptions363 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock363_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 363 depthFiveADPBQColumnBlock363 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock363_checked depthFiveADPBQColumnBlock363_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
