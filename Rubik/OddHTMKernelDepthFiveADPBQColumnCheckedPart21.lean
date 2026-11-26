module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart21
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions84 : ADPBQColumnExceptions := [
  (25, [⟨1, 5541, 15, false, 1954⟩, ⟨2, 23249, 10, false, 6275⟩, ⟨3, 5401, 4, false, 3384⟩, ⟨4, 39054, 3, false, 9745⟩, ⟨5, 11956, 4, false, 1840⟩, ⟨6, 12093, 7, false, 6659⟩, ⟨7, 11929, 4, false, 1954⟩, ⟨8, 39543, 6, false, 6275⟩, ⟨9, 12071, 3, false, 6161⟩, ⟨11, 5590, 11, false, 5384⟩, ⟨12, 23185, 2, false, 5384⟩, ⟨13, 5477, 8, false, 2023⟩, ⟨14, 39117, 13, false, 6161⟩, ⟨17, 23363, 2, false, 7187⟩, ⟨18, 21933, 2, true, 6663⟩, ⟨20, 9007, 15, true, 3404⟩])
]

def depthFiveADPBQColumnBlock84 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock84 depthFiveADPBQColumnExceptions84

private theorem depthFiveADPBQColumnBlock84_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 84 depthFiveADMHQColumnBlock84 depthFiveADPBQColumnExceptions84 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock84_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 84 depthFiveADPBQColumnBlock84 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock84_checked depthFiveADPBQColumnBlock84_reuse

def depthFiveADPBQColumnExceptions85 : ADPBQColumnExceptions := [
  (15, [⟨0, 23388, 2, false, 5171⟩, ⟨1, 5608, 0, true, 5200⟩, ⟨2, 23273, 10, false, 6993⟩, ⟨5, 11991, 3, false, 6881⟩, ⟨6, 12016, 4, false, 6616⟩, ⟨7, 11887, 5, true, 5200⟩, ⟨8, 39513, 14, false, 6993⟩, ⟨9, 12035, 8, false, 6881⟩, ⟨10, 39597, 1, false, 6881⟩, ⟨11, 5554, 11, false, 5510⟩, ⟨12, 23209, 9, false, 5510⟩, ⟨13, 5510, 0, false, 5510⟩, ⟨14, 39093, 13, false, 6881⟩, ⟨15, 23305, 5, false, 5510⟩, ⟨19, 5608, 0, true, 5200⟩, ⟨21, 23273, 10, false, 6993⟩, ⟨33, 13465, 12, false, 5429⟩, ⟨44, 14073, 4, false, 6993⟩, ⟨78, 22475, 8, false, 7047⟩, ⟨80, 40108, 7, false, 5429⟩, ⟨89, 22057, 4, false, 5429⟩])
]

def depthFiveADPBQColumnBlock85 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock85 depthFiveADPBQColumnExceptions85

private theorem depthFiveADPBQColumnBlock85_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 85 depthFiveADMHQColumnBlock85 depthFiveADPBQColumnExceptions85 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock85_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 85 depthFiveADPBQColumnBlock85 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock85_checked depthFiveADPBQColumnBlock85_reuse

def depthFiveADPBQColumnExceptions86 : ADPBQColumnExceptions := [
  (6, [⟨0, 23305, 5, false, 5510⟩, ⟨2, 23209, 9, false, 5510⟩, ⟨3, 5510, 0, false, 5510⟩, ⟨4, 39093, 13, false, 6881⟩, ⟨5, 11887, 5, true, 5200⟩, ⟨6, 12035, 8, false, 6881⟩, ⟨7, 11991, 3, false, 6881⟩, ⟨8, 39597, 1, false, 6881⟩, ⟨9, 12016, 4, false, 6616⟩, ⟨10, 39513, 14, false, 6993⟩, ⟨11, 5608, 0, true, 5200⟩, ⟨12, 23273, 10, false, 6993⟩, ⟨16, 5510, 0, false, 5510⟩, ⟨20, 9108, 15, false, 5429⟩, ⟨29, 11887, 5, true, 5200⟩, ⟨38, 13465, 12, false, 5429⟩, ⟨40, 5608, 0, true, 5200⟩, ⟨44, 14157, 12, false, 9059⟩, ⟨52, 22475, 8, false, 7047⟩, ⟨88, 13143, 1, true, 6635⟩, ⟨97, 40108, 7, false, 5429⟩]),
  (50, [⟨0, 23209, 9, false, 5510⟩, ⟨1, 5510, 0, false, 5510⟩, ⟨2, 23305, 5, false, 5510⟩, ⟨3, 5554, 11, false, 5510⟩, ⟨5, 11551, 9, true, 5200⟩, ⟨6, 11991, 3, false, 6881⟩, ⟨7, 12035, 8, false, 6881⟩, ⟨8, 39093, 13, false, 6881⟩, ⟨10, 39335, 6, false, 6993⟩, ⟨11, 5272, 11, true, 5200⟩, ⟨12, 23609, 2, false, 6993⟩, ⟨13, 5191, 0, false, 5191⟩, ⟨26, 22057, 4, false, 5429⟩, ⟨28, 13143, 1, true, 6635⟩, ⟨29, 11551, 9, true, 5200⟩, ⟨31, 13883, 8, false, 6639⟩, ⟨40, 5272, 11, true, 5200⟩, ⟨44, 13883, 8, false, 6639⟩, ⟨50, 8343, 1, false, 7047⟩, ⟨88, 13465, 12, false, 5429⟩, ⟨97, 39831, 8, true, 6635⟩])
]

def depthFiveADPBQColumnBlock86 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock86 depthFiveADPBQColumnExceptions86

private theorem depthFiveADPBQColumnBlock86_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 86 depthFiveADMHQColumnBlock86 depthFiveADPBQColumnExceptions86 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock86_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 86 depthFiveADPBQColumnBlock86 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock86_checked depthFiveADPBQColumnBlock86_reuse

def depthFiveADPBQColumnExceptions87 : ADPBQColumnExceptions := [
  (31, [⟨0, 23257, 2, false, 5263⟩, ⟨1, 5464, 11, false, 5200⟩, ⟨2, 23399, 4, true, 6993⟩, ⟨3, 5599, 8, false, 5263⟩, ⟨5, 11623, 3, false, 5200⟩, ⟨7, 12007, 8, false, 5200⟩, ⟨8, 39045, 2, true, 6993⟩, ⟨9, 11560, 0, false, 11560⟩, ⟨10, 39309, 10, true, 6993⟩, ⟨11, 5200, 0, false, 5200⟩, ⟨12, 23577, 12, true, 6993⟩, ⟨15, 23593, 10, false, 5263⟩, ⟨28, 13188, 2, false, 5200⟩, ⟨30, 40167, 8, true, 6993⟩, ⟨31, 13833, 1, true, 6993⟩, ⟨33, 12997, 12, false, 5200⟩, ⟨36, 40167, 8, true, 6993⟩, ⟨41, 8867, 3, true, 6993⟩, ⟨44, 13833, 1, true, 6993⟩, ⟨47, 8079, 9, true, 6993⟩, ⟨53, 40079, 0, true, 6993⟩, ⟨54, 37222, 14, false, 5200⟩, ⟨69, 23593, 10, false, 5263⟩, ⟨89, 22185, 6, true, 6993⟩, ⟨98, 23873, 13, false, 3405⟩, ⟨101, 25955, 5, true, 6932⟩, ⟨103, 15831, 11, false, 923⟩, ⟨114, 18783, 13, true, 1167⟩, ⟨117, 19142, 6, false, 3405⟩, ⟨120, 13363, 5, true, 6229⟩]),
  (40, [⟨0, 23273, 10, false, 6993⟩, ⟨1, 5455, 9, false, 5191⟩, ⟨4, 39513, 14, false, 6993⟩, ⟨5, 11632, 12, false, 6616⟩, ⟨6, 11887, 5, true, 5200⟩, ⟨7, 12016, 4, false, 6616⟩, ⟨9, 11551, 9, true, 5200⟩, ⟨11, 5191, 0, false, 5191⟩, ⟨12, 23572, 10, false, 5171⟩, ⟨13, 5272, 11, true, 5200⟩, ⟨14, 39335, 6, false, 6993⟩, ⟨15, 23609, 2, false, 6993⟩, ⟨16, 5608, 0, true, 5200⟩, ⟨23, 12989, 2, false, 6948⟩, ⟨27, 39513, 14, false, 6993⟩, ⟨42, 5191, 0, false, 5191⟩, ⟨61, 11551, 9, true, 5200⟩, ⟨63, 22161, 12, false, 6959⟩, ⟨98, 23857, 12, true, 918⟩, ⟨103, 15827, 11, false, 927⟩, ⟨107, 28591, 14, true, 7659⟩, ⟨112, 2049, 0, true, 1943⟩, ⟨114, 18779, 13, true, 1259⟩, ⟨115, 34194, 12, false, 3596⟩, ⟨119, 3254, 6, true, 182⟩, ⟨120, 13358, 6, true, 905⟩])
]

def depthFiveADPBQColumnBlock87 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock87 depthFiveADPBQColumnExceptions87

private theorem depthFiveADPBQColumnBlock87_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 87 depthFiveADMHQColumnBlock87 depthFiveADPBQColumnExceptions87 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock87_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 87 depthFiveADPBQColumnBlock87 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock87_checked depthFiveADPBQColumnBlock87_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
