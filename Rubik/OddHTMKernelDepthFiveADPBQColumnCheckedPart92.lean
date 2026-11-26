module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart92
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions368 : ADPBQColumnExceptions := [
  (20, [⟨0, 5191, 0, false, 5191⟩, ⟨1, 39335, 6, false, 6993⟩, ⟨2, 11551, 9, true, 5200⟩, ⟨4, 11632, 12, false, 6616⟩, ⟨7, 23609, 2, false, 6993⟩, ⟨8, 5272, 11, true, 5200⟩, ⟨9, 39597, 1, false, 6881⟩, ⟨10, 5510, 0, false, 5510⟩, ⟨11, 39093, 13, false, 6881⟩, ⟨12, 12035, 8, false, 6881⟩, ⟨13, 23209, 9, false, 5510⟩, ⟨14, 11991, 3, false, 6881⟩, ⟨15, 5554, 11, false, 5510⟩, ⟨19, 39335, 6, false, 6993⟩, ⟨21, 11551, 9, true, 5200⟩, ⟨39, 22799, 9, false, 8433⟩, ⟨41, 13143, 1, true, 6635⟩, ⟨47, 13883, 8, false, 6639⟩, ⟨64, 8343, 1, false, 7047⟩, ⟨81, 9108, 15, false, 5429⟩, ⟨82, 21875, 13, true, 6635⟩]),
  (41, [⟨0, 5263, 0, false, 5263⟩, ⟨1, 39309, 10, true, 6993⟩, ⟨2, 11623, 3, false, 5200⟩, ⟨3, 23593, 10, false, 5263⟩, ⟨5, 23399, 4, true, 6993⟩, ⟨7, 23577, 12, true, 6993⟩, ⟨8, 5200, 0, false, 5200⟩, ⟨10, 5464, 11, false, 5200⟩, ⟨11, 39045, 2, true, 6993⟩, ⟨12, 12007, 8, false, 5200⟩, ⟨13, 23257, 2, false, 5263⟩, ⟨14, 11896, 2, false, 11560⟩, ⟨15, 5599, 8, false, 5263⟩, ⟨18, 40079, 0, true, 6993⟩, ⟨22, 23399, 4, true, 6993⟩, ⟨25, 23593, 10, false, 5263⟩, ⟨26, 40079, 0, true, 6993⟩, ⟨31, 8079, 9, true, 6993⟩, ⟨33, 9153, 11, true, 6993⟩, ⟨38, 8867, 3, true, 6993⟩, ⟨39, 22739, 5, true, 6993⟩, ⟨49, 21965, 4, false, 5200⟩, ⟨53, 21965, 4, false, 5200⟩, ⟨54, 22828, 7, false, 5200⟩, ⟨62, 12997, 12, false, 5200⟩, ⟨63, 40167, 8, true, 6993⟩, ⟨83, 9041, 15, true, 6993⟩, ⟨91, 13559, 14, true, 6993⟩, ⟨97, 8776, 13, false, 5200⟩, ⟨98, 15230, 13, true, 1093⟩, ⟨103, 24472, 4, true, 6229⟩, ⟨114, 20221, 2, false, 754⟩, ⟨117, 20580, 6, true, 1093⟩, ⟨119, 15011, 1, false, 995⟩]),
  (57, [⟨0, 5272, 11, true, 5200⟩, ⟨3, 23609, 2, false, 6993⟩, ⟨4, 11551, 9, true, 5200⟩, ⟨5, 23388, 2, false, 5171⟩, ⟨6, 39335, 6, false, 6993⟩, ⟨8, 5191, 0, false, 5191⟩, ⟨9, 39513, 14, false, 6993⟩, ⟨10, 5455, 9, false, 5191⟩, ⟨12, 12016, 4, false, 6616⟩, ⟨13, 23273, 10, false, 6993⟩, ⟨15, 5608, 0, true, 5200⟩, ⟨17, 5272, 11, true, 5200⟩, ⟨20, 12989, 2, false, 6948⟩, ⟨26, 40068, 6, false, 6948⟩, ⟨35, 5191, 0, false, 5191⟩, ⟨61, 39513, 14, false, 6993⟩, ⟨68, 13828, 4, false, 6948⟩, ⟨98, 15235, 12, true, 182⟩, ⟨101, 40238, 0, true, 6416⟩, ⟨103, 24463, 4, true, 7659⟩, ⟨107, 36518, 14, true, 9747⟩, ⟨112, 12873, 8, false, 6111⟩, ⟨114, 20213, 2, true, 1422⟩, ⟨117, 20591, 2, false, 2747⟩, ⟨119, 15015, 1, false, 999⟩, ⟨120, 4959, 0, true, 1259⟩])
]

def depthFiveADPBQColumnBlock368 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock368 depthFiveADPBQColumnExceptions368

private theorem depthFiveADPBQColumnBlock368_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 368 depthFiveADMHQColumnBlock368 depthFiveADPBQColumnExceptions368 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock368_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 368 depthFiveADPBQColumnBlock368 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock368_checked depthFiveADPBQColumnBlock368_reuse

def depthFiveADPBQColumnExceptions369 : ADPBQColumnExceptions := [
  (2, [⟨0, 5171, 0, false, 5171⟩, ⟨1, 39282, 4, false, 9025⟩, ⟨2, 11531, 8, false, 6616⟩, ⟨3, 23618, 10, false, 5191⟩, ⟨4, 11535, 3, false, 6616⟩, ⟨5, 23339, 12, true, 6635⟩, ⟨7, 23634, 2, false, 5191⟩, ⟨8, 5175, 11, false, 5171⟩, ⟨10, 5437, 11, false, 5429⟩, ⟨11, 39022, 13, false, 5429⟩, ⟨12, 12107, 14, true, 6635⟩, ⟨13, 23165, 4, false, 5510⟩, ⟨14, 11919, 12, false, 6881⟩, ⟨15, 5624, 6, false, 5510⟩, ⟨21, 11531, 8, false, 6616⟩, ⟨22, 23339, 12, true, 6635⟩, ⟨30, 22083, 4, true, 5200⟩, ⟨42, 39022, 13, false, 5429⟩, ⟨43, 5437, 11, false, 5429⟩, ⟨45, 5437, 11, false, 5429⟩])
]

def depthFiveADPBQColumnBlock369 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock369 depthFiveADPBQColumnExceptions369

private theorem depthFiveADPBQColumnBlock369_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 369 depthFiveADMHQColumnBlock369 depthFiveADPBQColumnExceptions369 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock369_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 369 depthFiveADPBQColumnBlock369 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock369_checked depthFiveADPBQColumnBlock369_reuse

def depthFiveADPBQColumnExceptions370 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock370 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock370 depthFiveADPBQColumnExceptions370

private theorem depthFiveADPBQColumnBlock370_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 370 depthFiveADMHQColumnBlock370 depthFiveADPBQColumnExceptions370 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock370_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 370 depthFiveADPBQColumnBlock370 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock370_checked depthFiveADPBQColumnBlock370_reuse

def depthFiveADPBQColumnExceptions371 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock371 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock371 depthFiveADPBQColumnExceptions371

private theorem depthFiveADPBQColumnBlock371_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 371 depthFiveADMHQColumnBlock371 depthFiveADPBQColumnExceptions371 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock371_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 371 depthFiveADPBQColumnBlock371 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock371_checked depthFiveADPBQColumnBlock371_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
