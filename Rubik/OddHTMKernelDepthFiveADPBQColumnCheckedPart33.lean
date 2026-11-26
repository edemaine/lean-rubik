module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart33
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions132 : ADPBQColumnExceptions := [
  (35, [⟨0, 22547, 10, false, 8433⟩, ⟨1, 9063, 4, false, 8433⟩, ⟨2, 21947, 12, false, 7047⟩, ⟨3, 8483, 2, false, 7047⟩, ⟨4, 37359, 12, false, 6639⟩, ⟨5, 13075, 12, true, 5200⟩, ⟨6, 14127, 3, false, 9059⟩, ⟨7, 13499, 2, false, 6639⟩, ⟨8, 39759, 11, false, 9059⟩, ⟨9, 13707, 5, false, 6948⟩, ⟨10, 40023, 3, false, 6993⟩, ⟨11, 8799, 5, false, 6993⟩, ⟨13, 8147, 9, false, 6959⟩, ⟨14, 37094, 3, false, 6948⟩, ⟨15, 22883, 8, false, 6959⟩, ⟨19, 9063, 4, false, 8433⟩, ⟨22, 13075, 12, true, 5200⟩, ⟨24, 9063, 4, false, 8433⟩, ⟨28, 13902, 3, false, 5429⟩, ⟨31, 13121, 2, false, 6881⟩, ⟨36, 37293, 2, true, 6635⟩, ⟨44, 13121, 2, false, 6881⟩, ⟨56, 40019, 9, false, 6993⟩, ⟨62, 8321, 7, true, 6635⟩, ⟨92, 39022, 13, false, 5429⟩, ⟨104, 23339, 12, true, 6635⟩, ⟨109, 23339, 12, true, 6635⟩]),
  (39, [⟨0, 22551, 10, false, 7047⟩, ⟨1, 9059, 0, false, 9059⟩, ⟨3, 8487, 2, false, 8433⟩, ⟨4, 37355, 8, false, 9059⟩, ⟨5, 13070, 6, true, 5200⟩, ⟨6, 14123, 4, false, 6639⟩, ⟨7, 13503, 4, false, 7047⟩, ⟨8, 39755, 12, false, 8433⟩, ⟨9, 13714, 8, false, 6948⟩, ⟨10, 40019, 9, false, 6993⟩, ⟨11, 8795, 8, false, 6993⟩, ⟨12, 22083, 4, true, 5200⟩, ⟨13, 8151, 3, false, 6959⟩, ⟨14, 37099, 9, false, 6948⟩, ⟨15, 22887, 5, false, 6959⟩, ⟨19, 9059, 0, false, 9059⟩, ⟨20, 8305, 9, false, 5429⟩, ⟨22, 13070, 6, true, 5200⟩, ⟨24, 9059, 0, false, 9059⟩, ⟨26, 22721, 15, true, 6635⟩, ⟨28, 13917, 10, true, 6635⟩, ⟨31, 13105, 2, false, 5510⟩, ⟨44, 13105, 2, false, 5510⟩, ⟨47, 8799, 5, false, 6993⟩, ⟨64, 13075, 12, true, 5200⟩, ⟨86, 39008, 1, false, 5429⟩]),
  (54, [⟨0, 22447, 1, false, 5263⟩, ⟨1, 9041, 15, true, 6993⟩, ⟨2, 21847, 5, false, 5200⟩, ⟨3, 8502, 14, false, 5263⟩, ⟨4, 37336, 1, false, 11560⟩, ⟨5, 13015, 9, false, 5200⟩, ⟨7, 13559, 14, true, 6993⟩, ⟨8, 39736, 1, false, 5200⟩, ⟨9, 13768, 6, false, 11560⟩, ⟨10, 40001, 7, true, 6993⟩, ⟨11, 8776, 13, false, 5200⟩, ⟨12, 22185, 6, true, 6993⟩, ⟨13, 8047, 9, false, 5263⟩, ⟨15, 22902, 6, false, 5263⟩, ⟨20, 8388, 15, false, 5200⟩, ⟨24, 9041, 15, true, 6993⟩, ⟨30, 37222, 14, false, 5200⟩, ⟨36, 37222, 14, false, 5200⟩, ⟨38, 13833, 1, true, 6993⟩, ⟨39, 40079, 0, true, 6993⟩, ⟨41, 8079, 9, true, 6993⟩, ⟨53, 37151, 13, true, 6993⟩, ⟨54, 40167, 8, true, 6993⟩, ⟨63, 22828, 7, false, 5200⟩, ⟨98, 20221, 2, false, 754⟩, ⟨103, 19335, 8, true, 6932⟩, ⟨107, 26411, 15, false, 995⟩, ⟨114, 15230, 13, true, 1093⟩, ⟨117, 15494, 11, false, 754⟩, ⟨119, 4955, 0, true, 1167⟩])
]

def depthFiveADPBQColumnBlock132 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock132 depthFiveADPBQColumnExceptions132

private theorem depthFiveADPBQColumnBlock132_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 132 depthFiveADMHQColumnBlock132 depthFiveADPBQColumnExceptions132 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock132_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 132 depthFiveADPBQColumnBlock132 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock132_checked depthFiveADPBQColumnBlock132_reuse

def depthFiveADPBQColumnExceptions133 : ADPBQColumnExceptions := [
  (5, [⟨0, 22456, 13, true, 5200⟩, ⟨1, 9025, 0, false, 9025⟩, ⟨3, 8517, 7, false, 6993⟩, ⟨4, 37327, 8, true, 5200⟩, ⟨8, 39727, 1, false, 5191⟩, ⟨9, 13759, 3, true, 5200⟩, ⟨10, 39985, 9, false, 9025⟩, ⟨11, 8767, 8, false, 5191⟩, ⟨13, 8056, 1, true, 5200⟩, ⟨14, 37127, 12, false, 6993⟩, ⟨15, 22917, 15, false, 6993⟩, ⟨17, 22456, 13, true, 5200⟩, ⟨20, 8399, 14, false, 6959⟩, ⟨23, 13798, 15, false, 6948⟩, ⟨26, 22743, 10, false, 6959⟩, ⟨39, 40068, 6, false, 6948⟩, ⟨42, 8767, 8, false, 5191⟩, ⟨50, 9148, 14, false, 6948⟩, ⟨63, 22833, 6, false, 6959⟩, ⟨98, 20213, 2, true, 1422⟩, ⟨101, 28455, 1, false, 927⟩, ⟨107, 26415, 1, true, 1355⟩, ⟨114, 15235, 12, true, 182⟩, ⟨115, 31259, 3, false, 14087⟩, ⟨117, 15499, 11, false, 747⟩, ⟨120, 15015, 1, false, 999⟩])
]

def depthFiveADPBQColumnBlock133 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock133 depthFiveADPBQColumnExceptions133

private theorem depthFiveADPBQColumnBlock133_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 133 depthFiveADMHQColumnBlock133 depthFiveADPBQColumnExceptions133 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock133_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 133 depthFiveADPBQColumnBlock133 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock133_checked depthFiveADPBQColumnBlock133_reuse

def depthFiveADPBQColumnExceptions134 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock134 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock134 depthFiveADPBQColumnExceptions134

private theorem depthFiveADPBQColumnBlock134_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 134 depthFiveADMHQColumnBlock134 depthFiveADPBQColumnExceptions134 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock134_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 134 depthFiveADPBQColumnBlock134 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock134_checked depthFiveADPBQColumnBlock134_reuse

def depthFiveADPBQColumnExceptions135 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock135 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock135 depthFiveADPBQColumnExceptions135

private theorem depthFiveADPBQColumnBlock135_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 135 depthFiveADMHQColumnBlock135 depthFiveADPBQColumnExceptions135 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock135_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 135 depthFiveADPBQColumnBlock135 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock135_checked depthFiveADPBQColumnBlock135_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
