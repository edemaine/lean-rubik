module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart27
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions108 : ADPBQColumnExceptions := [
  (36, [⟨0, 24028, 1, false, 6948⟩, ⟨1, 6993, 0, false, 6993⟩, ⟨2, 23956, 10, true, 5200⟩, ⟨4, 38351, 13, false, 6959⟩, ⟨5, 14123, 4, false, 6639⟩, ⟨6, 11313, 11, false, 6959⟩, ⟨7, 11268, 15, true, 5200⟩, ⟨8, 38879, 1, false, 6993⟩, ⟨9, 13503, 4, false, 7047⟩, ⟨10, 37355, 8, false, 9059⟩, ⟨11, 8487, 2, false, 8433⟩, ⟨13, 9059, 0, false, 9059⟩, ⟨14, 39755, 12, false, 8433⟩, ⟨19, 6993, 0, false, 6993⟩, ⟨21, 23956, 10, true, 5200⟩, ⟨23, 12111, 6, true, 6635⟩, ⟨29, 14123, 4, false, 6639⟩, ⟨31, 11279, 11, false, 6993⟩, ⟨39, 39563, 6, false, 6881⟩, ⟨41, 5429, 0, false, 5429⟩, ⟨47, 5638, 14, false, 5510⟩, ⟨49, 39008, 1, false, 5429⟩, ⟨51, 11268, 15, true, 5200⟩, ⟨83, 37278, 8, false, 5429⟩, ⟨89, 22721, 15, true, 6635⟩, ⟨90, 22721, 15, true, 6635⟩]),
  (47, [⟨0, 24033, 1, false, 6959⟩, ⟨1, 6988, 7, true, 5200⟩, ⟨2, 23961, 13, false, 6993⟩, ⟨3, 6959, 0, false, 6959⟩, ⟨4, 38340, 13, false, 6948⟩, ⟨5, 14127, 3, false, 9059⟩, ⟨7, 11279, 11, false, 6993⟩, ⟨8, 38868, 2, true, 5200⟩, ⟨9, 13499, 2, false, 6639⟩, ⟨10, 37359, 12, false, 6639⟩, ⟨11, 8483, 2, false, 7047⟩, ⟨12, 22547, 10, false, 8433⟩, ⟨13, 9063, 4, false, 8433⟩, ⟨14, 39759, 11, false, 9059⟩, ⟨15, 21947, 12, false, 7047⟩, ⟨24, 6988, 7, true, 5200⟩, ⟨32, 23961, 13, false, 6993⟩, ⟨33, 12107, 14, true, 6635⟩, ⟨35, 38868, 2, true, 5200⟩, ⟨39, 39567, 14, false, 6881⟩, ⟨43, 37359, 12, false, 6639⟩, ⟨47, 5624, 6, false, 5510⟩, ⟨49, 39022, 13, false, 5429⟩, ⟨54, 38879, 1, false, 6993⟩, ⟨63, 23339, 12, true, 6635⟩, ⟨80, 37293, 2, true, 6635⟩, ⟨81, 37293, 2, true, 6635⟩, ⟨89, 22705, 5, false, 5429⟩, ⟨119, 4235, 10, false, 3569⟩])
]

def depthFiveADPBQColumnBlock108 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock108 depthFiveADPBQColumnExceptions108

private theorem depthFiveADPBQColumnBlock108_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 108 depthFiveADMHQColumnBlock108 depthFiveADPBQColumnExceptions108 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock108_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 108 depthFiveADPBQColumnBlock108 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock108_checked depthFiveADPBQColumnBlock108_reuse

def depthFiveADPBQColumnExceptions109 : ADPBQColumnExceptions := [
  (12, [⟨0, 23961, 13, false, 6993⟩, ⟨1, 6959, 0, false, 6959⟩, ⟨2, 24033, 1, false, 6959⟩, ⟨3, 6988, 7, true, 5200⟩, ⟨4, 38868, 2, true, 5200⟩, ⟨6, 11279, 11, false, 6993⟩, ⟨7, 11308, 11, false, 6948⟩, ⟨9, 13075, 12, true, 5200⟩, ⟨10, 37094, 3, false, 6948⟩, ⟨11, 8147, 9, false, 6959⟩, ⟨12, 22883, 8, false, 6959⟩, ⟨13, 8799, 5, false, 6993⟩, ⟨14, 40023, 3, false, 6993⟩, ⟨15, 22090, 14, true, 5200⟩, ⟨27, 38868, 2, true, 5200⟩, ⟨37, 38868, 2, true, 5200⟩, ⟨61, 13075, 12, true, 5200⟩, ⟨98, 22333, 13, true, 182⟩, ⟨101, 29392, 6, true, 6416⟩, ⟨112, 3596, 0, false, 3596⟩, ⟨114, 16601, 13, true, 905⟩, ⟨119, 4158, 0, true, 918⟩, ⟨120, 14240, 6, true, 1259⟩]),
  (17, [⟨0, 23956, 10, true, 5200⟩, ⟨1, 6948, 0, false, 6948⟩, ⟨3, 6993, 0, false, 6993⟩, ⟨4, 38879, 1, false, 6993⟩, ⟨5, 13714, 8, false, 6948⟩, ⟨6, 11268, 15, true, 5200⟩, ⟨7, 11313, 11, false, 6959⟩, ⟨8, 38351, 13, false, 6959⟩, ⟨9, 13070, 6, true, 5200⟩, ⟨11, 8151, 3, false, 6959⟩, ⟨12, 22887, 5, false, 6959⟩, ⟨13, 8795, 8, false, 6993⟩, ⟨14, 40019, 9, false, 6993⟩, ⟨17, 23956, 10, true, 5200⟩, ⟨34, 23956, 10, true, 5200⟩, ⟨57, 11268, 15, true, 5200⟩, ⟨77, 22083, 4, true, 5200⟩, ⟨98, 22325, 13, true, 202⟩, ⟨101, 29383, 8, true, 7659⟩, ⟨112, 3576, 4, false, 79⟩, ⟨114, 16585, 13, true, 918⟩, ⟨115, 31925, 2, false, 11564⟩, ⟨119, 4173, 0, true, 905⟩, ⟨120, 14254, 3, false, 5849⟩])
]

def depthFiveADPBQColumnBlock109 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock109 depthFiveADPBQColumnExceptions109

private theorem depthFiveADPBQColumnBlock109_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 109 depthFiveADMHQColumnBlock109 depthFiveADPBQColumnExceptions109 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock109_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 109 depthFiveADPBQColumnBlock109 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock109_checked depthFiveADPBQColumnBlock109_reuse

def depthFiveADPBQColumnExceptions110 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock110 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock110 depthFiveADPBQColumnExceptions110

private theorem depthFiveADPBQColumnBlock110_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 110 depthFiveADMHQColumnBlock110 depthFiveADPBQColumnExceptions110 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock110_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 110 depthFiveADPBQColumnBlock110 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock110_checked depthFiveADPBQColumnBlock110_reuse

def depthFiveADPBQColumnExceptions111 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock111 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock111 depthFiveADPBQColumnExceptions111

private theorem depthFiveADPBQColumnBlock111_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 111 depthFiveADMHQColumnBlock111 depthFiveADPBQColumnExceptions111 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock111_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 111 depthFiveADPBQColumnBlock111 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock111_checked depthFiveADPBQColumnBlock111_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
