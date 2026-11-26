module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart93
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions372 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock372 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock372 depthFiveADPBQColumnExceptions372

private theorem depthFiveADPBQColumnBlock372_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 372 depthFiveADMHQColumnBlock372 depthFiveADPBQColumnExceptions372 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock372_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 372 depthFiveADPBQColumnBlock372 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock372_checked depthFiveADPBQColumnBlock372_reuse

def depthFiveADPBQColumnExceptions373 : ADPBQColumnExceptions := [
  (11, [⟨0, 7062, 3, false, 5510⟩, ⟨2, 11382, 8, false, 5510⟩, ⟨3, 23883, 1, false, 5510⟩, ⟨4, 11201, 11, false, 6881⟩, ⟨5, 22917, 15, false, 6993⟩, ⟨6, 38819, 9, false, 6881⟩, ⟨7, 24087, 5, false, 6881⟩, ⟨8, 6881, 0, false, 6881⟩, ⟨10, 8056, 1, true, 5200⟩, ⟨11, 37127, 12, false, 6993⟩, ⟨12, 13759, 3, true, 5200⟩, ⟨15, 8767, 8, false, 5191⟩, ⟨18, 38694, 14, false, 5429⟩, ⟨20, 10959, 9, true, 6635⟩, ⟨29, 22917, 15, false, 6993⟩, ⟨31, 6639, 0, false, 6639⟩, ⟨40, 37127, 12, false, 6993⟩, ⟨70, 24209, 10, false, 9059⟩, ⟨88, 24102, 6, false, 5429⟩, ⟨92, 6899, 5, true, 6635⟩])
]

def depthFiveADPBQColumnBlock373 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock373 depthFiveADPBQColumnExceptions373

private theorem depthFiveADPBQColumnBlock373_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 373 depthFiveADMHQColumnBlock373 depthFiveADPBQColumnExceptions373 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock373_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 373 depthFiveADPBQColumnBlock373 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock373_checked depthFiveADPBQColumnBlock373_reuse

def depthFiveADPBQColumnExceptions374 : ADPBQColumnExceptions := [
  (20, [⟨1, 38351, 13, false, 6959⟩, ⟨2, 11313, 11, false, 6959⟩, ⟨3, 23956, 10, true, 5200⟩, ⟨4, 11268, 15, true, 5200⟩, ⟨5, 22887, 5, false, 6959⟩, ⟨6, 38879, 1, false, 6993⟩, ⟨8, 6948, 0, false, 6948⟩, ⟨9, 40019, 9, false, 6993⟩, ⟨10, 8151, 3, false, 6959⟩, ⟨12, 13714, 8, false, 6948⟩, ⟨13, 22083, 4, true, 5200⟩, ⟨14, 13070, 6, true, 5200⟩, ⟨15, 8795, 8, false, 6993⟩, ⟨16, 23956, 10, true, 5200⟩, ⟨73, 22083, 4, true, 5200⟩, ⟨98, 15997, 12, true, 1259⟩, ⟨101, 35820, 2, false, 747⟩, ⟨107, 39427, 10, true, 7124⟩, ⟨112, 14817, 10, false, 14087⟩, ⟨115, 7393, 3, true, 2359⟩, ⟨117, 23655, 15, false, 927⟩, ⟨119, 10638, 11, true, 1422⟩, ⟨120, 560, 0, true, 182⟩]),
  (25, [⟨0, 6988, 7, true, 5200⟩, ⟨2, 11308, 11, false, 6948⟩, ⟨3, 23961, 13, false, 6993⟩, ⟨5, 22883, 8, false, 6959⟩, ⟨6, 38868, 2, true, 5200⟩, ⟨7, 24033, 1, false, 6959⟩, ⟨8, 6959, 0, false, 6959⟩, ⟨9, 40023, 3, false, 6993⟩, ⟨10, 8147, 9, false, 6959⟩, ⟨11, 37094, 3, false, 6948⟩, ⟨13, 22090, 14, true, 5200⟩, ⟨14, 13075, 12, true, 5200⟩, ⟨15, 8799, 5, false, 6993⟩, ⟨34, 6988, 7, true, 5200⟩, ⟨57, 38868, 2, true, 5200⟩, ⟨66, 13075, 12, true, 5200⟩, ⟨76, 38868, 2, true, 5200⟩, ⟨98, 15989, 9, false, 5849⟩, ⟨101, 35831, 2, true, 1355⟩, ⟨103, 24852, 15, false, 747⟩, ⟨107, 39422, 8, true, 9747⟩, ⟨114, 21121, 1, true, 1422⟩, ⟨117, 23651, 1, false, 2747⟩, ⟨119, 10653, 2, false, 999⟩, ⟨120, 574, 0, true, 202⟩])
]

def depthFiveADPBQColumnBlock374 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock374 depthFiveADPBQColumnExceptions374

private theorem depthFiveADPBQColumnBlock374_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 374 depthFiveADMHQColumnBlock374 depthFiveADPBQColumnExceptions374 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock374_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 374 depthFiveADPBQColumnBlock374 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock374_checked depthFiveADPBQColumnBlock374_reuse

def depthFiveADPBQColumnExceptions375 : ADPBQColumnExceptions := [
  (28, [⟨0, 6948, 0, false, 6948⟩, ⟨1, 38879, 1, false, 6993⟩, ⟨2, 11268, 15, true, 5200⟩, ⟨3, 24028, 1, false, 6948⟩, ⟨5, 22551, 10, false, 7047⟩, ⟨6, 38351, 13, false, 6959⟩, ⟨7, 23956, 10, true, 5200⟩, ⟨8, 6993, 0, false, 6993⟩, ⟨9, 39755, 12, false, 8433⟩, ⟨10, 8487, 2, false, 8433⟩, ⟨11, 37355, 8, false, 9059⟩, ⟨12, 14123, 4, false, 6639⟩, ⟨13, 21951, 10, false, 6639⟩, ⟨14, 13503, 4, false, 7047⟩, ⟨15, 9059, 0, false, 9059⟩, ⟨19, 38879, 1, false, 6993⟩, ⟨32, 11268, 15, true, 5200⟩, ⟨33, 5429, 0, false, 5429⟩, ⟨39, 23173, 12, false, 5510⟩, ⟨45, 8487, 2, false, 8433⟩, ⟨47, 11915, 4, false, 6881⟩, ⟨49, 23343, 4, true, 6635⟩, ⟨71, 12111, 6, true, 6635⟩, ⟨75, 11279, 11, false, 6993⟩, ⟨81, 8305, 9, false, 5429⟩, ⟨82, 22721, 15, true, 6635⟩, ⟨91, 13917, 10, true, 6635⟩]),
  (33, [⟨0, 6959, 0, false, 6959⟩, ⟨1, 38868, 2, true, 5200⟩, ⟨2, 11279, 11, false, 6993⟩, ⟨3, 24033, 1, false, 6959⟩, ⟨4, 11308, 11, false, 6948⟩, ⟨5, 22547, 10, false, 8433⟩, ⟨6, 38340, 13, false, 6948⟩, ⟨7, 23961, 13, false, 6993⟩, ⟨8, 6988, 7, true, 5200⟩, ⟨9, 39759, 11, false, 9059⟩, ⟨10, 8483, 2, false, 7047⟩, ⟨11, 37359, 12, false, 6639⟩, ⟨12, 14127, 3, false, 9059⟩, ⟨13, 21947, 12, false, 7047⟩, ⟨14, 13499, 2, false, 6639⟩, ⟨15, 9063, 4, false, 8433⟩, ⟨22, 22547, 10, false, 8433⟩, ⟨24, 38868, 2, true, 5200⟩, ⟨29, 22547, 10, false, 8433⟩, ⟨33, 5437, 11, false, 5429⟩, ⟨41, 12107, 14, true, 6635⟩, ⟨47, 11919, 12, false, 6881⟩, ⟨58, 38879, 1, false, 6993⟩, ⟨80, 8321, 7, true, 6635⟩, ⟨82, 22705, 5, false, 5429⟩, ⟨84, 37293, 2, true, 6635⟩, ⟨115, 7538, 6, false, 5357⟩])
]

def depthFiveADPBQColumnBlock375 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock375 depthFiveADPBQColumnExceptions375

private theorem depthFiveADPBQColumnBlock375_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 375 depthFiveADMHQColumnBlock375 depthFiveADPBQColumnExceptions375 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock375_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 375 depthFiveADPBQColumnBlock375 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock375_checked depthFiveADPBQColumnBlock375_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
