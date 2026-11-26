module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart153
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions612 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock612 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock612 depthFiveADPBQColumnExceptions612

private theorem depthFiveADPBQColumnBlock612_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 612 depthFiveADMHQColumnBlock612 depthFiveADPBQColumnExceptions612 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock612_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 612 depthFiveADPBQColumnBlock612 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock612_checked depthFiveADPBQColumnBlock612_reuse

def depthFiveADPBQColumnExceptions613 : ADPBQColumnExceptions := [
  (50, [⟨0, 11531, 8, false, 6616⟩, ⟨1, 23618, 10, false, 5191⟩, ⟨2, 5171, 0, false, 5171⟩, ⟨4, 5175, 11, false, 5171⟩, ⟨5, 5429, 0, false, 5429⟩, ⟨7, 39266, 12, false, 9025⟩, ⟨8, 11535, 3, false, 6616⟩, ⟨9, 5638, 14, false, 5510⟩, ⟨10, 23343, 4, true, 6635⟩, ⟨11, 12111, 6, true, 6635⟩, ⟨12, 39008, 1, false, 5429⟩, ⟨13, 11915, 4, false, 6881⟩, ⟨14, 23173, 12, false, 5510⟩, ⟨15, 39563, 6, false, 6881⟩, ⟨18, 13075, 12, true, 5200⟩, ⟨22, 5429, 0, false, 5429⟩, ⟨26, 13075, 12, true, 5200⟩, ⟨42, 12111, 6, true, 6635⟩, ⟨67, 39008, 1, false, 5429⟩]),
  (62, [⟨0, 11632, 12, false, 6616⟩, ⟨1, 23609, 2, false, 6993⟩, ⟨2, 5272, 11, true, 5200⟩, ⟨4, 5191, 0, false, 5191⟩, ⟨5, 5510, 0, false, 5510⟩, ⟨7, 39335, 6, false, 6993⟩, ⟨8, 11551, 9, true, 5200⟩, ⟨9, 5554, 11, false, 5510⟩, ⟨10, 23305, 5, false, 5510⟩, ⟨11, 12035, 8, false, 6881⟩, ⟨12, 39093, 13, false, 6881⟩, ⟨13, 11991, 3, false, 6881⟩, ⟨14, 23209, 9, false, 5510⟩, ⟨15, 39597, 1, false, 6881⟩, ⟨19, 23609, 2, false, 6993⟩, ⟨21, 5272, 11, true, 5200⟩, ⟨23, 40108, 7, false, 5429⟩, ⟨31, 37127, 12, false, 6993⟩, ⟨39, 8343, 1, false, 7047⟩, ⟨42, 12035, 8, false, 6881⟩, ⟨83, 13465, 12, false, 5429⟩, ⟨89, 9108, 15, false, 5429⟩])
]

def depthFiveADPBQColumnBlock613 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock613 depthFiveADPBQColumnExceptions613

private theorem depthFiveADPBQColumnBlock613_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 613 depthFiveADMHQColumnBlock613 depthFiveADPBQColumnExceptions613 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock613_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 613 depthFiveADPBQColumnBlock613 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock613_checked depthFiveADPBQColumnBlock613_reuse

def depthFiveADPBQColumnExceptions614 : ADPBQColumnExceptions := [
  (28, [⟨1, 23577, 12, true, 6993⟩, ⟨2, 5200, 0, false, 5200⟩, ⟨4, 5263, 0, false, 5263⟩, ⟨5, 5464, 11, false, 5200⟩, ⟨6, 23593, 10, false, 5263⟩, ⟨7, 39309, 10, true, 6993⟩, ⟨8, 11623, 3, false, 5200⟩, ⟨9, 5599, 8, false, 5263⟩, ⟨10, 23399, 4, true, 6993⟩, ⟨11, 12007, 8, false, 5200⟩, ⟨12, 39045, 2, true, 6993⟩, ⟨14, 23257, 2, false, 5263⟩, ⟨23, 40167, 8, true, 6993⟩, ⟨28, 22156, 10, false, 5200⟩, ⟨30, 8867, 3, true, 6993⟩, ⟨31, 37151, 13, true, 6993⟩, ⟨41, 21965, 4, false, 5200⟩, ⟨44, 37151, 13, true, 6993⟩, ⟨49, 13188, 2, false, 5200⟩, ⟨53, 13188, 2, false, 5200⟩, ⟨54, 13784, 6, false, 5200⟩, ⟨59, 9153, 11, true, 6993⟩, ⟨71, 21965, 4, false, 5200⟩, ⟨98, 25955, 5, true, 6932⟩, ⟨103, 4808, 15, false, 754⟩, ⟨107, 18783, 13, true, 1167⟩, ⟨114, 36019, 1, false, 754⟩, ⟨117, 3259, 0, true, 1093⟩, ⟨119, 20799, 2, false, 995⟩]),
  (39, [⟨0, 11551, 9, true, 5200⟩, ⟨1, 23572, 10, false, 5171⟩, ⟨2, 5191, 0, false, 5191⟩, ⟨3, 39335, 6, false, 6993⟩, ⟨4, 5272, 11, true, 5200⟩, ⟨5, 5455, 9, false, 5191⟩, ⟨6, 23609, 2, false, 6993⟩, ⟨9, 5608, 0, true, 5200⟩, ⟨12, 39030, 8, false, 9025⟩, ⟨13, 11887, 5, true, 5200⟩, ⟨14, 23273, 10, false, 6993⟩, ⟨20, 40068, 6, false, 6948⟩, ⟨23, 40163, 7, false, 6959⟩, ⟨31, 37140, 12, false, 6948⟩, ⟨32, 5191, 0, false, 5191⟩, ⟨33, 40163, 7, false, 6959⟩, ⟨47, 37208, 7, false, 6948⟩, ⟨61, 5608, 0, true, 5200⟩, ⟨101, 15299, 11, false, 999⟩, ⟨103, 4822, 15, true, 1422⟩, ⟨112, 34887, 9, false, 14087⟩, ⟨114, 36014, 1, false, 747⟩, ⟨117, 3254, 6, true, 182⟩, ⟨119, 20795, 11, true, 1355⟩, ⟨120, 15827, 11, false, 927⟩])
]

def depthFiveADPBQColumnBlock614 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock614 depthFiveADPBQColumnExceptions614

private theorem depthFiveADPBQColumnBlock614_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 614 depthFiveADMHQColumnBlock614 depthFiveADPBQColumnExceptions614 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock614_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 614 depthFiveADPBQColumnBlock614 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock614_checked depthFiveADPBQColumnBlock614_reuse

def depthFiveADPBQColumnExceptions615 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock615 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock615 depthFiveADPBQColumnExceptions615

private theorem depthFiveADPBQColumnBlock615_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 615 depthFiveADMHQColumnBlock615 depthFiveADPBQColumnExceptions615 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock615_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 615 depthFiveADPBQColumnBlock615 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock615_checked depthFiveADPBQColumnBlock615_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
