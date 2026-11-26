module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart89
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions356 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock356 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock356 depthFiveADPBQColumnExceptions356

private theorem depthFiveADPBQColumnBlock356_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 356 depthFiveADMHQColumnBlock356 depthFiveADPBQColumnExceptions356 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock356_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 356 depthFiveADPBQColumnBlock356 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock356_checked depthFiveADPBQColumnBlock356_reuse

def depthFiveADPBQColumnExceptions357 : ADPBQColumnExceptions := [
  (35, [⟨0, 8147, 9, false, 6959⟩, ⟨1, 40023, 3, false, 6993⟩, ⟨4, 13707, 5, false, 6948⟩, ⟨5, 21947, 12, false, 7047⟩, ⟨6, 37094, 3, false, 6948⟩, ⟨7, 22090, 14, true, 5200⟩, ⟨8, 8799, 5, false, 6993⟩, ⟨9, 37359, 12, false, 6639⟩, ⟨10, 9063, 4, false, 8433⟩, ⟨11, 39759, 11, false, 9059⟩, ⟨12, 13499, 2, false, 6639⟩, ⟨13, 22547, 10, false, 8433⟩, ⟨14, 14127, 3, false, 9059⟩, ⟨15, 8483, 2, false, 7047⟩, ⟨24, 40023, 3, false, 6993⟩, ⟨32, 13075, 12, true, 5200⟩, ⟨33, 8321, 7, true, 6635⟩, ⟨39, 22009, 10, false, 5510⟩, ⟨45, 9063, 4, false, 8433⟩, ⟨47, 13121, 2, false, 6881⟩, ⟨49, 22705, 5, false, 5429⟩, ⟨52, 40019, 9, false, 6993⟩, ⟨82, 23339, 12, true, 6635⟩, ⟨84, 39022, 13, false, 5429⟩, ⟨89, 12107, 14, true, 6635⟩, ⟨114, 23825, 7, false, 2373⟩]),
  (39, [⟨0, 8151, 3, false, 6959⟩, ⟨1, 40019, 9, false, 6993⟩, ⟨2, 13070, 6, true, 5200⟩, ⟨3, 22887, 5, false, 6959⟩, ⟨6, 37099, 9, false, 6948⟩, ⟨7, 22083, 4, true, 5200⟩, ⟨8, 8795, 8, false, 6993⟩, ⟨9, 37355, 8, false, 9059⟩, ⟨10, 9059, 0, false, 9059⟩, ⟨11, 39755, 12, false, 8433⟩, ⟨12, 13503, 4, false, 7047⟩, ⟨13, 22551, 10, false, 7047⟩, ⟨14, 14123, 4, false, 6639⟩, ⟨15, 8487, 2, false, 8433⟩, ⟨19, 40019, 9, false, 6993⟩, ⟨21, 13070, 6, true, 5200⟩, ⟨31, 8799, 5, false, 6993⟩, ⟨32, 13070, 6, true, 5200⟩, ⟨33, 8305, 9, false, 5429⟩, ⟨39, 22025, 10, false, 6881⟩, ⟨47, 13105, 2, false, 5510⟩, ⟨49, 22721, 15, true, 6635⟩, ⟨50, 13075, 12, true, 5200⟩, ⟨71, 13917, 10, true, 6635⟩, ⟨83, 5429, 0, false, 5429⟩, ⟨112, 12130, 5, false, 928⟩]),
  (54, [⟨0, 8047, 9, false, 5263⟩, ⟨1, 40001, 7, true, 6993⟩, ⟨2, 13015, 9, false, 5200⟩, ⟨3, 22902, 6, false, 5263⟩, ⟨4, 13768, 6, false, 11560⟩, ⟨5, 21847, 5, false, 5200⟩, ⟨7, 22185, 6, true, 6993⟩, ⟨8, 8776, 13, false, 5200⟩, ⟨9, 37336, 1, false, 11560⟩, ⟨10, 9041, 15, true, 6993⟩, ⟨11, 39736, 1, false, 5200⟩, ⟨12, 13559, 14, true, 6993⟩, ⟨15, 8502, 14, false, 5263⟩, ⟨17, 8047, 9, false, 5263⟩, ⟨26, 37151, 13, true, 6993⟩, ⟨28, 8079, 9, true, 6993⟩, ⟨30, 22828, 7, false, 5200⟩, ⟨38, 8079, 9, true, 6993⟩, ⟨41, 13833, 1, true, 6993⟩, ⟨44, 8867, 3, true, 6993⟩, ⟨49, 22739, 5, true, 6993⟩, ⟨52, 40079, 0, true, 6993⟩, ⟨53, 22739, 5, true, 6993⟩, ⟨54, 22156, 10, false, 5200⟩, ⟨63, 37222, 14, false, 5200⟩, ⟨98, 18783, 13, true, 1167⟩, ⟨101, 36019, 1, false, 754⟩, ⟨103, 20799, 2, false, 995⟩, ⟨107, 40092, 12, true, 1093⟩, ⟨114, 23873, 13, false, 3405⟩, ⟨117, 24158, 6, true, 1167⟩, ⟨119, 13363, 5, true, 6229⟩, ⟨120, 3259, 0, true, 1093⟩])
]

def depthFiveADPBQColumnBlock357 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock357 depthFiveADPBQColumnExceptions357

private theorem depthFiveADPBQColumnBlock357_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 357 depthFiveADMHQColumnBlock357 depthFiveADPBQColumnExceptions357 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock357_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 357 depthFiveADPBQColumnBlock357 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock357_checked depthFiveADPBQColumnBlock357_reuse

def depthFiveADPBQColumnExceptions358 : ADPBQColumnExceptions := [
  (5, [⟨0, 8056, 1, true, 5200⟩, ⟨3, 22917, 15, false, 6993⟩, ⟨4, 13759, 3, true, 5200⟩, ⟨6, 37127, 12, false, 6993⟩, ⟨7, 22180, 4, false, 5171⟩, ⟨8, 8767, 8, false, 5191⟩, ⟨9, 37327, 8, true, 5200⟩, ⟨10, 9025, 0, false, 9025⟩, ⟨11, 39727, 1, false, 5191⟩, ⟨12, 13548, 12, false, 5171⟩, ⟨13, 22456, 13, true, 5200⟩, ⟨14, 14073, 4, false, 6993⟩, ⟨15, 8517, 7, false, 6993⟩, ⟨28, 8075, 2, false, 6959⟩, ⟨31, 8871, 15, false, 6959⟩, ⟨33, 8399, 14, false, 6959⟩, ⟨35, 8767, 8, false, 5191⟩, ⟨39, 21973, 10, false, 6948⟩, ⟨42, 39727, 1, false, 5191⟩, ⟨50, 12989, 2, false, 6948⟩, ⟨61, 37327, 8, true, 5200⟩, ⟨98, 18779, 13, true, 1259⟩, ⟨101, 36014, 1, false, 747⟩, ⟨103, 20795, 11, true, 1355⟩, ⟨114, 23857, 12, true, 918⟩, ⟨117, 24163, 4, true, 9747⟩, ⟨119, 13358, 6, true, 905⟩])
]

def depthFiveADPBQColumnBlock358 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock358 depthFiveADPBQColumnExceptions358

private theorem depthFiveADPBQColumnBlock358_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 358 depthFiveADMHQColumnBlock358 depthFiveADPBQColumnExceptions358 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock358_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 358 depthFiveADPBQColumnBlock358 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock358_checked depthFiveADPBQColumnBlock358_reuse

def depthFiveADPBQColumnExceptions359 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock359 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock359 depthFiveADPBQColumnExceptions359

private theorem depthFiveADPBQColumnBlock359_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 359 depthFiveADMHQColumnBlock359 depthFiveADPBQColumnExceptions359 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock359_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 359 depthFiveADPBQColumnBlock359 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock359_checked depthFiveADPBQColumnBlock359_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
