module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart145
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions580 : ADPBQColumnExceptions := [
  (7, [⟨0, 13759, 3, true, 5200⟩, ⟨2, 8767, 8, false, 5191⟩, ⟨3, 37127, 12, false, 6993⟩, ⟨4, 8056, 1, true, 5200⟩, ⟨6, 22917, 15, false, 6993⟩, ⟨8, 13024, 2, false, 6616⟩, ⟨9, 8517, 7, false, 6993⟩, ⟨10, 21856, 10, false, 6616⟩, ⟨11, 13548, 12, false, 5171⟩, ⟨12, 39727, 1, false, 5191⟩, ⟨13, 14073, 4, false, 6993⟩, ⟨14, 22456, 13, true, 5200⟩, ⟨17, 13759, 3, true, 5200⟩, ⟨28, 22833, 6, false, 6959⟩, ⟨32, 8767, 8, false, 5191⟩, ⟨41, 22743, 10, false, 6959⟩, ⟨61, 8517, 7, false, 6993⟩, ⟨98, 28455, 1, false, 927⟩, ⟨101, 18955, 12, true, 905⟩, ⟨103, 3390, 6, true, 918⟩, ⟨107, 15235, 12, true, 182⟩, ⟨112, 33386, 6, false, 3596⟩, ⟨115, 26649, 13, true, 1943⟩, ⟨117, 4959, 0, true, 1259⟩, ⟨119, 24463, 4, true, 7659⟩])
]

def depthFiveADPBQColumnBlock580 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock580 depthFiveADPBQColumnExceptions580

private theorem depthFiveADPBQColumnBlock580_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 580 depthFiveADMHQColumnBlock580 depthFiveADPBQColumnExceptions580 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock580_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 580 depthFiveADPBQColumnBlock580 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock580_checked depthFiveADPBQColumnBlock580_reuse

def depthFiveADPBQColumnExceptions581 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock581 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock581 depthFiveADPBQColumnExceptions581

private theorem depthFiveADPBQColumnBlock581_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 581 depthFiveADMHQColumnBlock581 depthFiveADPBQColumnExceptions581 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock581_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 581 depthFiveADPBQColumnBlock581 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock581_checked depthFiveADPBQColumnBlock581_reuse

def depthFiveADPBQColumnExceptions582 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock582 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock582 depthFiveADPBQColumnExceptions582

private theorem depthFiveADPBQColumnBlock582_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 582 depthFiveADMHQColumnBlock582 depthFiveADPBQColumnExceptions582 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock582_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 582 depthFiveADPBQColumnBlock582 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock582_checked depthFiveADPBQColumnBlock582_reuse

def depthFiveADPBQColumnExceptions583 : ADPBQColumnExceptions := [
  (15, [⟨0, 14073, 4, false, 6993⟩, ⟨4, 8517, 7, false, 6993⟩, ⟨5, 8767, 8, false, 5191⟩, ⟨6, 22456, 13, true, 5200⟩, ⟨7, 39727, 1, false, 5191⟩, ⟨9, 8056, 1, true, 5200⟩, ⟨11, 13024, 2, false, 6616⟩, ⟨13, 13759, 3, true, 5200⟩, ⟨14, 22917, 15, false, 6993⟩, ⟨15, 37127, 12, false, 6993⟩, ⟨22, 8767, 8, false, 5191⟩, ⟨27, 8517, 7, false, 6993⟩, ⟨33, 37140, 12, false, 6948⟩, ⟨52, 9148, 14, false, 6948⟩, ⟨61, 8056, 1, true, 5200⟩, ⟨98, 28591, 14, true, 7659⟩, ⟨101, 18779, 13, true, 1259⟩, ⟨103, 3254, 6, true, 182⟩, ⟨107, 15299, 11, false, 999⟩, ⟨112, 33314, 4, false, 1198⟩, ⟨114, 40103, 15, false, 2747⟩, ⟨115, 27081, 5, false, 6111⟩, ⟨117, 4822, 15, true, 1422⟩, ⟨119, 24163, 4, true, 9747⟩]),
  (24, [⟨0, 14068, 0, false, 14068⟩, ⟨1, 21847, 5, false, 5200⟩, ⟨2, 9041, 15, true, 6993⟩, ⟨4, 8502, 14, false, 5263⟩, ⟨5, 8776, 13, false, 5200⟩, ⟨6, 22447, 1, false, 5263⟩, ⟨7, 39736, 1, false, 5200⟩, ⟨8, 13559, 14, true, 6993⟩, ⟨9, 8047, 9, false, 5263⟩, ⟨10, 22185, 6, true, 6993⟩, ⟨11, 13015, 9, false, 5200⟩, ⟨12, 40001, 7, true, 6993⟩, ⟨13, 13768, 6, false, 11560⟩, ⟨14, 22902, 6, false, 5263⟩, ⟨15, 37116, 2, false, 14068⟩, ⟨23, 37151, 13, true, 6993⟩, ⟨26, 13833, 1, true, 6993⟩, ⟨28, 22739, 5, true, 6993⟩, ⟨31, 40167, 8, true, 6993⟩, ⟨35, 13559, 14, true, 6993⟩, ⟨38, 22739, 5, true, 6993⟩, ⟨39, 8867, 3, true, 6993⟩, ⟨49, 13784, 6, false, 5200⟩, ⟨52, 9153, 11, true, 6993⟩, ⟨53, 13784, 6, false, 5200⟩, ⟨59, 8079, 9, true, 6993⟩, ⟨76, 22447, 1, false, 5263⟩, ⟨90, 5200, 0, false, 5200⟩, ⟨98, 28600, 14, true, 6229⟩, ⟨102, 39309, 10, true, 6993⟩, ⟨103, 3259, 0, true, 1093⟩, ⟨107, 15303, 11, false, 995⟩, ⟨108, 23399, 4, true, 6993⟩, ⟨114, 40092, 12, true, 1093⟩, ⟨117, 4808, 15, false, 754⟩, ⟨119, 24158, 6, true, 1167⟩]),
  (36, [⟨0, 14116, 4, false, 2080⟩, ⟨1, 21959, 9, false, 6203⟩, ⟨2, 9052, 4, true, 1195⟩, ⟨3, 37348, 5, false, 2080⟩, ⟨4, 8495, 3, false, 6303⟩, ⟨5, 8788, 0, false, 8788⟩, ⟨6, 22559, 9, false, 6303⟩, ⟨7, 39748, 14, true, 1195⟩, ⟨8, 13511, 3, false, 6203⟩, ⟨9, 8159, 2, false, 8145⟩, ⟨10, 22100, 4, true, 8788⟩, ⟨11, 13063, 3, false, 7396⟩, ⟨12, 40012, 5, false, 2999⟩, ⟨13, 13720, 3, false, 12328⟩, ⟨15, 37080, 4, false, 3628⟩, ⟨20, 37287, 7, false, 6203⟩, ⟨21, 9052, 4, true, 1195⟩, ⟨23, 37087, 5, true, 8788⟩, ⟨24, 21959, 9, false, 6203⟩, ⟨31, 40191, 14, true, 6357⟩, ⟨32, 9052, 4, true, 1195⟩, ⟨35, 13511, 3, false, 6203⟩, ⟨36, 8322, 5, true, 1195⟩, ⟨38, 22715, 10, false, 6203⟩, ⟨44, 40191, 14, true, 6357⟩, ⟨50, 22019, 4, true, 6357⟩]),
  (43, [⟨0, 14123, 4, false, 6639⟩, ⟨1, 21951, 10, false, 6639⟩, ⟨2, 9059, 0, false, 9059⟩, ⟨3, 37355, 8, false, 9059⟩, ⟨4, 8487, 2, false, 8433⟩, ⟨5, 8795, 8, false, 6993⟩, ⟨6, 22551, 10, false, 7047⟩, ⟨7, 39755, 12, false, 8433⟩, ⟨8, 13503, 4, false, 7047⟩, ⟨9, 8151, 3, false, 6959⟩, ⟨11, 13070, 6, true, 5200⟩, ⟨12, 40019, 9, false, 6993⟩, ⟨14, 22887, 5, false, 6959⟩, ⟨15, 37099, 9, false, 6948⟩, ⟨16, 37355, 8, false, 9059⟩, ⟨18, 13917, 10, true, 6635⟩, ⟨19, 21951, 10, false, 6639⟩, ⟨20, 37278, 8, false, 5429⟩, ⟨26, 13917, 10, true, 6635⟩, ⟨28, 22721, 15, true, 6635⟩, ⟨29, 8795, 8, false, 6993⟩, ⟨39, 8799, 5, false, 6993⟩, ⟨40, 13070, 6, true, 5200⟩, ⟨44, 40182, 7, false, 5510⟩, ⟨68, 40023, 3, false, 6993⟩, ⟨86, 23343, 4, true, 6635⟩, ⟨97, 23343, 4, true, 6635⟩, ⟨104, 39008, 1, false, 5429⟩, ⟨117, 4845, 10, false, 2373⟩]),
  (47, [⟨0, 14127, 3, false, 9059⟩, ⟨1, 21947, 12, false, 7047⟩, ⟨2, 9063, 4, false, 8433⟩, ⟨3, 37359, 12, false, 6639⟩, ⟨4, 8483, 2, false, 7047⟩, ⟨5, 8799, 5, false, 6993⟩, ⟨6, 22547, 10, false, 8433⟩, ⟨7, 39759, 11, false, 9059⟩, ⟨8, 13499, 2, false, 6639⟩, ⟨9, 8147, 9, false, 6959⟩, ⟨10, 22090, 14, true, 5200⟩, ⟨11, 13075, 12, true, 5200⟩, ⟨12, 40023, 3, false, 6993⟩, ⟨13, 13707, 5, false, 6948⟩, ⟨14, 22883, 8, false, 6959⟩, ⟨21, 9063, 4, false, 8433⟩, ⟨28, 22705, 5, false, 5429⟩, ⟨29, 8799, 5, false, 6993⟩, ⟨31, 40197, 7, false, 6881⟩, ⟨36, 8321, 7, true, 6635⟩, ⟨39, 8795, 8, false, 6993⟩, ⟨44, 40197, 7, false, 6881⟩, ⟨62, 37293, 2, true, 6635⟩, ⟨72, 22083, 4, true, 5200⟩, ⟨109, 39022, 13, false, 5429⟩])
]

def depthFiveADPBQColumnBlock583 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock583 depthFiveADPBQColumnExceptions583

private theorem depthFiveADPBQColumnBlock583_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 583 depthFiveADMHQColumnBlock583 depthFiveADPBQColumnExceptions583 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock583_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 583 depthFiveADPBQColumnBlock583 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock583_checked depthFiveADPBQColumnBlock583_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
