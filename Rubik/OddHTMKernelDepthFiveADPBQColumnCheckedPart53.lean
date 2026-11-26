module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart53
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions212 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock212 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock212 depthFiveADPBQColumnExceptions212

private theorem depthFiveADPBQColumnBlock212_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 212 depthFiveADMHQColumnBlock212 depthFiveADPBQColumnExceptions212 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock212_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 212 depthFiveADPBQColumnBlock212 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock212_checked depthFiveADPBQColumnBlock212_reuse

def depthFiveADPBQColumnExceptions213 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock213 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock213 depthFiveADPBQColumnExceptions213

private theorem depthFiveADPBQColumnBlock213_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 213 depthFiveADMHQColumnBlock213 depthFiveADPBQColumnExceptions213 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock213_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 213 depthFiveADPBQColumnBlock213 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock213_checked depthFiveADPBQColumnBlock213_reuse

def depthFiveADPBQColumnExceptions214 : ADPBQColumnExceptions := [
  (8, [⟨0, 37096, 2, false, 12328⟩, ⟨1, 13076, 6, true, 8788⟩, ⟨2, 40020, 1, false, 8788⟩, ⟨3, 13704, 3, false, 3628⟩, ⟨5, 39756, 12, true, 1195⟩, ⟨6, 8145, 0, false, 8145⟩, ⟨7, 8796, 3, false, 2999⟩, ⟨8, 22087, 5, false, 7396⟩, ⟨9, 22545, 8, false, 6303⟩, ⟨10, 13497, 5, false, 6203⟩, ⟨11, 21945, 8, false, 6203⟩, ⟨12, 9060, 6, true, 1195⟩, ⟨13, 37356, 3, false, 2080⟩, ⟨14, 8481, 2, false, 6303⟩, ⟨15, 14124, 6, false, 2080⟩, ⟨22, 39756, 12, true, 1195⟩, ⟨29, 39756, 12, true, 1195⟩, ⟨30, 13711, 3, true, 8788⟩, ⟨33, 22706, 9, true, 1195⟩, ⟨35, 22087, 5, false, 7396⟩, ⟨39, 13119, 12, true, 6357⟩, ⟨47, 22010, 9, true, 1190⟩, ⟨54, 8793, 5, false, 7401⟩, ⟨63, 13907, 15, false, 6203⟩, ⟨120, 20561, 11, true, 1317⟩]),
  (11, [⟨0, 37094, 3, false, 6948⟩, ⟨1, 13075, 12, true, 5200⟩, ⟨2, 40023, 3, false, 6993⟩, ⟨3, 13707, 5, false, 6948⟩, ⟨4, 22883, 8, false, 6959⟩, ⟨5, 39759, 11, false, 9059⟩, ⟨6, 8147, 9, false, 6959⟩, ⟨7, 8799, 5, false, 6993⟩, ⟨8, 22090, 14, true, 5200⟩, ⟨9, 22547, 10, false, 8433⟩, ⟨10, 13499, 2, false, 6639⟩, ⟨11, 21947, 12, false, 7047⟩, ⟨12, 9063, 4, false, 8433⟩, ⟨13, 37359, 12, false, 6639⟩, ⟨14, 8483, 2, false, 7047⟩, ⟨15, 14127, 3, false, 9059⟩, ⟨31, 22083, 4, true, 5200⟩, ⟨33, 22705, 5, false, 5429⟩, ⟨35, 22090, 14, true, 5200⟩, ⟨39, 13121, 2, false, 6881⟩, ⟨41, 37293, 2, true, 6635⟩, ⟨47, 22009, 10, false, 5510⟩, ⟨53, 8321, 7, true, 6635⟩, ⟨67, 9063, 4, false, 8433⟩, ⟨89, 39022, 13, false, 5429⟩]),
  (18, [⟨0, 37099, 9, false, 6948⟩, ⟨2, 40019, 9, false, 6993⟩, ⟨3, 13714, 8, false, 6948⟩, ⟨4, 22887, 5, false, 6959⟩, ⟨5, 39755, 12, false, 8433⟩, ⟨6, 8151, 3, false, 6959⟩, ⟨7, 8795, 8, false, 6993⟩, ⟨8, 22083, 4, true, 5200⟩, ⟨9, 22551, 10, false, 7047⟩, ⟨10, 13503, 4, false, 7047⟩, ⟨11, 21951, 10, false, 6639⟩, ⟨12, 9059, 0, false, 9059⟩, ⟨13, 37355, 8, false, 9059⟩, ⟨14, 8487, 2, false, 8433⟩, ⟨15, 14123, 4, false, 6639⟩, ⟨21, 40019, 9, false, 6993⟩, ⟨22, 39755, 12, false, 8433⟩, ⟨24, 13070, 6, true, 5200⟩, ⟨39, 13105, 2, false, 5510⟩, ⟨41, 37278, 8, false, 5429⟩, ⟨47, 22025, 10, false, 6881⟩, ⟨59, 13917, 10, true, 6635⟩, ⟨80, 23343, 4, true, 6635⟩, ⟨81, 23343, 4, true, 6635⟩, ⟨82, 5429, 0, false, 5429⟩, ⟨98, 36492, 1, true, 1348⟩]),
  (24, [⟨0, 37080, 4, false, 3628⟩, ⟨1, 13063, 3, false, 7396⟩, ⟨2, 40012, 5, false, 2999⟩, ⟨3, 13720, 3, false, 12328⟩, ⟨5, 39748, 14, true, 1195⟩, ⟨6, 8159, 2, false, 8145⟩, ⟨7, 8788, 0, false, 8788⟩, ⟨8, 22100, 4, true, 8788⟩, ⟨9, 22559, 9, false, 6303⟩, ⟨10, 13511, 3, false, 6203⟩, ⟨11, 21959, 9, false, 6203⟩, ⟨12, 9052, 4, true, 1195⟩, ⟨13, 37348, 5, false, 2080⟩, ⟨14, 8495, 3, false, 6303⟩, ⟨15, 14116, 4, false, 2080⟩, ⟨20, 22876, 7, false, 7396⟩, ⟨22, 39748, 14, true, 1195⟩, ⟨27, 22895, 1, false, 8145⟩, ⟨33, 22715, 10, false, 6203⟩, ⟨42, 21959, 9, false, 6203⟩, ⟨44, 22096, 7, false, 5896⟩, ⟨50, 40031, 3, false, 7401⟩, ⟨53, 8322, 5, true, 1195⟩, ⟨68, 22019, 4, true, 6357⟩, ⟨115, 38076, 12, true, 1888⟩]),
  (63, [⟨0, 37127, 12, false, 6993⟩, ⟨1, 13024, 2, false, 6616⟩, ⟨2, 39985, 9, false, 9025⟩, ⟨3, 13759, 3, true, 5200⟩, ⟨4, 22917, 15, false, 6993⟩, ⟨5, 39727, 1, false, 5191⟩, ⟨6, 8056, 1, true, 5200⟩, ⟨7, 8767, 8, false, 5191⟩, ⟨9, 22456, 13, true, 5200⟩, ⟨11, 21856, 10, false, 6616⟩, ⟨13, 37327, 8, true, 5200⟩, ⟨14, 8517, 7, false, 6993⟩, ⟨15, 14073, 4, false, 6993⟩, ⟨16, 13759, 3, true, 5200⟩, ⟨26, 8075, 2, false, 6959⟩, ⟨47, 21973, 10, false, 6948⟩, ⟨66, 8517, 7, false, 6993⟩, ⟨98, 36518, 14, true, 9747⟩, ⟨103, 15015, 1, false, 999⟩, ⟨107, 24053, 10, false, 5849⟩, ⟨112, 9580, 5, false, 1473⟩, ⟨114, 26415, 1, true, 1355⟩, ⟨115, 38135, 6, false, 7409⟩, ⟨117, 13446, 6, true, 202⟩])
]

def depthFiveADPBQColumnBlock214 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock214 depthFiveADPBQColumnExceptions214

private theorem depthFiveADPBQColumnBlock214_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 214 depthFiveADMHQColumnBlock214 depthFiveADPBQColumnExceptions214 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock214_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 214 depthFiveADPBQColumnBlock214 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock214_checked depthFiveADPBQColumnBlock214_reuse

def depthFiveADPBQColumnExceptions215 : ADPBQColumnExceptions := [
  (8, [⟨1, 13015, 9, false, 5200⟩, ⟨2, 40001, 7, true, 6993⟩, ⟨3, 13768, 6, false, 11560⟩, ⟨4, 22902, 6, false, 5263⟩, ⟨5, 39736, 1, false, 5200⟩, ⟨6, 8047, 9, false, 5263⟩, ⟨7, 8776, 13, false, 5200⟩, ⟨8, 22185, 6, true, 6993⟩, ⟨9, 22447, 1, false, 5263⟩, ⟨10, 13559, 14, true, 6993⟩, ⟨11, 21847, 5, false, 5200⟩, ⟨12, 9041, 15, true, 6993⟩, ⟨14, 8502, 14, false, 5263⟩, ⟨15, 14068, 0, false, 14068⟩, ⟨23, 22739, 5, true, 6993⟩, ⟨26, 8079, 9, true, 6993⟩, ⟨28, 37151, 13, true, 6993⟩, ⟨35, 22185, 6, true, 6993⟩, ⟨36, 13784, 6, false, 5200⟩, ⟨37, 22902, 6, false, 5263⟩, ⟨38, 37151, 13, true, 6993⟩, ⟨39, 13188, 2, false, 5200⟩, ⟨47, 21965, 4, false, 5200⟩, ⟨49, 8388, 15, false, 5200⟩, ⟨53, 8388, 15, false, 5200⟩, ⟨54, 8867, 3, true, 6993⟩, ⟨59, 13833, 1, true, 6993⟩, ⟨62, 22828, 7, false, 5200⟩, ⟨85, 12007, 8, false, 5200⟩, ⟨103, 15011, 1, false, 995⟩, ⟨105, 5200, 0, false, 5200⟩, ⟨107, 24061, 4, true, 6932⟩, ⟨114, 26411, 15, false, 995⟩, ⟨117, 13461, 15, false, 923⟩, ⟨120, 20580, 6, true, 1093⟩])
]

def depthFiveADPBQColumnBlock215 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock215 depthFiveADPBQColumnExceptions215

private theorem depthFiveADPBQColumnBlock215_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 215 depthFiveADMHQColumnBlock215 depthFiveADPBQColumnExceptions215 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock215_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 215 depthFiveADPBQColumnBlock215 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock215_checked depthFiveADPBQColumnBlock215_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
