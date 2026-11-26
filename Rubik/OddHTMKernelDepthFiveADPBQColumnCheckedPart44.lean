module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart44
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions176 : ADPBQColumnExceptions := [
  (4, [⟨1, 11313, 11, false, 6959⟩, ⟨2, 38351, 13, false, 6959⟩, ⟨3, 11268, 15, true, 5200⟩, ⟨4, 23956, 10, true, 5200⟩, ⟨5, 37099, 9, false, 6948⟩, ⟨6, 6993, 0, false, 6993⟩, ⟨7, 6948, 0, false, 6948⟩, ⟨8, 24028, 1, false, 6948⟩, ⟨9, 22083, 4, true, 5200⟩, ⟨11, 22887, 5, false, 6959⟩, ⟨12, 8151, 3, false, 6959⟩, ⟨14, 8795, 8, false, 6993⟩, ⟨15, 13070, 6, true, 5200⟩, ⟨16, 11268, 15, true, 5200⟩, ⟨34, 38879, 1, false, 6993⟩, ⟨42, 22887, 5, false, 6959⟩, ⟨98, 39422, 8, true, 9747⟩, ⟨101, 21121, 1, true, 1422⟩, ⟨114, 29392, 6, true, 6416⟩, ⟨117, 14240, 6, true, 1259⟩, ⟨120, 23651, 1, false, 2747⟩]),
  (15, [⟨0, 38868, 2, true, 5200⟩, ⟨3, 11279, 11, false, 6993⟩, ⟨4, 23961, 13, false, 6993⟩, ⟨5, 37094, 3, false, 6948⟩, ⟨6, 6988, 7, true, 5200⟩, ⟨7, 6959, 0, false, 6959⟩, ⟨8, 24033, 1, false, 6959⟩, ⟨9, 22090, 14, true, 5200⟩, ⟨10, 13707, 5, false, 6948⟩, ⟨11, 22883, 8, false, 6959⟩, ⟨12, 8147, 9, false, 6959⟩, ⟨13, 40023, 3, false, 6993⟩, ⟨14, 8799, 5, false, 6993⟩, ⟨15, 13075, 12, true, 5200⟩, ⟨17, 38868, 2, true, 5200⟩, ⟨57, 6988, 7, true, 5200⟩, ⟨70, 6607, 8, false, 5171⟩, ⟨79, 5171, 0, false, 5171⟩, ⟨101, 21137, 15, false, 999⟩, ⟨103, 10638, 11, true, 1422⟩, ⟨107, 22325, 13, true, 202⟩, ⟨114, 29383, 8, true, 7659⟩, ⟨115, 39658, 14, true, 359⟩, ⟨117, 14254, 3, false, 5849⟩]),
  (44, [⟨0, 38340, 13, false, 6948⟩, ⟨1, 11279, 11, false, 6993⟩, ⟨2, 38868, 2, true, 5200⟩, ⟨3, 11308, 11, false, 6948⟩, ⟨4, 24033, 1, false, 6959⟩, ⟨5, 37359, 12, false, 6639⟩, ⟨6, 6959, 0, false, 6959⟩, ⟨7, 6988, 7, true, 5200⟩, ⟨8, 23961, 13, false, 6993⟩, ⟨9, 21947, 12, false, 7047⟩, ⟨10, 14127, 3, false, 9059⟩, ⟨11, 22547, 10, false, 8433⟩, ⟨12, 8483, 2, false, 7047⟩, ⟨13, 39759, 11, false, 9059⟩, ⟨14, 9063, 4, false, 8433⟩, ⟨15, 13499, 2, false, 6639⟩, ⟨33, 23339, 12, true, 6635⟩, ⟨39, 11919, 12, false, 6881⟩, ⟨40, 22547, 10, false, 8433⟩, ⟨41, 39022, 13, false, 5429⟩, ⟨44, 23956, 10, true, 5200⟩, ⟨47, 23165, 4, false, 5510⟩, ⟨51, 6988, 7, true, 5200⟩, ⟨63, 12107, 14, true, 6635⟩, ⟨80, 22705, 5, false, 5429⟩]),
  (49, [⟨0, 38351, 13, false, 6959⟩, ⟨1, 11268, 15, true, 5200⟩, ⟨2, 38879, 1, false, 6993⟩, ⟨3, 11313, 11, false, 6959⟩, ⟨4, 24028, 1, false, 6948⟩, ⟨5, 37355, 8, false, 9059⟩, ⟨6, 6948, 0, false, 6948⟩, ⟨7, 6993, 0, false, 6993⟩, ⟨8, 23956, 10, true, 5200⟩, ⟨9, 21951, 10, false, 6639⟩, ⟨11, 22551, 10, false, 7047⟩, ⟨12, 8487, 2, false, 8433⟩, ⟨13, 39755, 12, false, 8433⟩, ⟨15, 13503, 4, false, 7047⟩, ⟨21, 38879, 1, false, 6993⟩, ⟨23, 23343, 4, true, 6635⟩, ⟨35, 23956, 10, true, 5200⟩, ⟨39, 11915, 4, false, 6881⟩, ⟨46, 23956, 10, true, 5200⟩, ⟨53, 5429, 0, false, 5429⟩, ⟨59, 12111, 6, true, 6635⟩, ⟨75, 38868, 2, true, 5200⟩, ⟨89, 37278, 8, false, 5429⟩])
]

def depthFiveADPBQColumnBlock176 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock176 depthFiveADPBQColumnExceptions176

private theorem depthFiveADPBQColumnBlock176_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 176 depthFiveADMHQColumnBlock176 depthFiveADPBQColumnExceptions176 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock176_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 176 depthFiveADPBQColumnBlock176 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock176_checked depthFiveADPBQColumnBlock176_reuse

def depthFiveADPBQColumnExceptions177 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock177 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock177 depthFiveADPBQColumnExceptions177

private theorem depthFiveADPBQColumnBlock177_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 177 depthFiveADMHQColumnBlock177 depthFiveADPBQColumnExceptions177 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock177_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 177 depthFiveADPBQColumnBlock177 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock177_checked depthFiveADPBQColumnBlock177_reuse

def depthFiveADPBQColumnExceptions178 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock178 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock178 depthFiveADPBQColumnExceptions178

private theorem depthFiveADPBQColumnBlock178_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 178 depthFiveADMHQColumnBlock178 depthFiveADPBQColumnExceptions178 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock178_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 178 depthFiveADPBQColumnBlock178 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock178_checked depthFiveADPBQColumnBlock178_reuse

def depthFiveADPBQColumnExceptions179 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock179 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock179 depthFiveADPBQColumnExceptions179

private theorem depthFiveADPBQColumnBlock179_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 179 depthFiveADMHQColumnBlock179 depthFiveADPBQColumnExceptions179 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock179_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 179 depthFiveADPBQColumnBlock179 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock179_checked depthFiveADPBQColumnBlock179_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
