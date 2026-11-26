module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart86
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions344 : ADPBQColumnExceptions := [
  (9, [⟨0, 9237, 15, false, 6881⟩, ⟨1, 37278, 8, false, 5429⟩, ⟨2, 13917, 10, true, 6635⟩, ⟨4, 13105, 2, false, 5510⟩, ⟨5, 24218, 4, false, 5191⟩, ⟨6, 40182, 7, false, 5510⟩, ⟨7, 22721, 15, true, 6635⟩, ⟨8, 8305, 9, false, 5429⟩, ⟨9, 38682, 12, false, 5191⟩, ⟨10, 6607, 8, false, 5171⟩, ⟨11, 38666, 2, false, 9025⟩, ⟨12, 10936, 11, false, 6616⟩, ⟨13, 24234, 10, false, 9025⟩, ⟨14, 10927, 3, false, 5171⟩, ⟨15, 6616, 0, false, 6616⟩, ⟨19, 37278, 8, false, 5429⟩, ⟨23, 6988, 7, true, 5200⟩, ⟨24, 37278, 8, false, 5429⟩, ⟨46, 8305, 9, false, 5429⟩, ⟨50, 12111, 6, true, 6635⟩, ⟨107, 35318, 2, false, 1108⟩])
]

def depthFiveADPBQColumnBlock344 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock344 depthFiveADPBQColumnExceptions344

private theorem depthFiveADPBQColumnBlock344_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 344 depthFiveADMHQColumnBlock344 depthFiveADPBQColumnExceptions344 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock344_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 344 depthFiveADPBQColumnBlock344 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock344_checked depthFiveADPBQColumnBlock344_reuse

def depthFiveADPBQColumnExceptions345 : ADPBQColumnExceptions := [
  (3, [⟨2, 13714, 8, false, 6948⟩, ⟨3, 22083, 4, true, 5200⟩, ⟨4, 13070, 6, true, 5200⟩, ⟨5, 24028, 1, false, 6948⟩, ⟨6, 40019, 9, false, 6993⟩, ⟨7, 22887, 5, false, 6959⟩, ⟨8, 8151, 3, false, 6959⟩, ⟨9, 38879, 1, false, 6993⟩, ⟨10, 6948, 0, false, 6948⟩, ⟨11, 38351, 13, false, 6959⟩, ⟨12, 11313, 11, false, 6959⟩, ⟨13, 23956, 10, true, 5200⟩, ⟨14, 11268, 15, true, 5200⟩, ⟨15, 6993, 0, false, 6993⟩, ⟨27, 13070, 6, true, 5200⟩, ⟨101, 39422, 8, true, 9747⟩, ⟨103, 23651, 1, false, 2747⟩, ⟨107, 35831, 2, true, 1355⟩, ⟨114, 22333, 13, true, 182⟩, ⟨117, 24852, 15, false, 747⟩, ⟨119, 14240, 6, true, 1259⟩]),
  (10, [⟨0, 8799, 5, false, 6993⟩, ⟨1, 37094, 3, false, 6948⟩, ⟨4, 13075, 12, true, 5200⟩, ⟨5, 24033, 1, false, 6959⟩, ⟨6, 40023, 3, false, 6993⟩, ⟨7, 22883, 8, false, 6959⟩, ⟨8, 8147, 9, false, 6959⟩, ⟨9, 38868, 2, true, 5200⟩, ⟨10, 6959, 0, false, 6959⟩, ⟨12, 11308, 11, false, 6948⟩, ⟨13, 23961, 13, false, 6993⟩, ⟨15, 6988, 7, true, 5200⟩, ⟨22, 24033, 1, false, 6959⟩, ⟨35, 8147, 9, false, 6959⟩, ⟨98, 16585, 13, true, 918⟩, ⟨101, 39427, 10, true, 7124⟩, ⟨103, 23655, 15, false, 927⟩, ⟨112, 13658, 8, false, 1189⟩, ⟨114, 22325, 13, true, 202⟩, ⟨117, 24863, 15, true, 1355⟩, ⟨120, 4173, 0, true, 905⟩])
]

def depthFiveADPBQColumnBlock345 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock345 depthFiveADPBQColumnExceptions345

private theorem depthFiveADPBQColumnBlock345_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 345 depthFiveADMHQColumnBlock345 depthFiveADPBQColumnExceptions345 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock345_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 345 depthFiveADPBQColumnBlock345 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock345_checked depthFiveADPBQColumnBlock345_reuse

def depthFiveADPBQColumnExceptions346 : ADPBQColumnExceptions := [
  (36, [⟨0, 8767, 8, false, 5191⟩, ⟨1, 37127, 12, false, 6993⟩, ⟨2, 13759, 3, true, 5200⟩, ⟨4, 13024, 2, false, 6616⟩, ⟨5, 24087, 5, false, 6881⟩, ⟨7, 22917, 15, false, 6993⟩, ⟨8, 8056, 1, true, 5200⟩, ⟨9, 38819, 9, false, 6881⟩, ⟨10, 6881, 0, false, 6881⟩, ⟨12, 11382, 8, false, 5510⟩, ⟨13, 23883, 1, false, 5510⟩, ⟨14, 11201, 11, false, 6881⟩, ⟨15, 7062, 3, false, 5510⟩, ⟨19, 37127, 12, false, 6993⟩, ⟨21, 13759, 3, true, 5200⟩, ⟨32, 13759, 3, true, 5200⟩, ⟨39, 24209, 10, false, 9059⟩, ⟨41, 10959, 9, true, 6635⟩, ⟨47, 11027, 9, false, 7047⟩, ⟨63, 38694, 14, false, 5429⟩, ⟨80, 6899, 5, true, 6635⟩, ⟨91, 11367, 0, true, 6635⟩])
]

def depthFiveADPBQColumnBlock346 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock346 depthFiveADPBQColumnExceptions346

private theorem depthFiveADPBQColumnBlock346_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 346 depthFiveADMHQColumnBlock346 depthFiveADPBQColumnExceptions346 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock346_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 346 depthFiveADPBQColumnBlock346 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock346_checked depthFiveADPBQColumnBlock346_reuse

def depthFiveADPBQColumnExceptions347 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock347 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock347 depthFiveADPBQColumnExceptions347

private theorem depthFiveADPBQColumnBlock347_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 347 depthFiveADMHQColumnBlock347 depthFiveADPBQColumnExceptions347 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock347_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 347 depthFiveADPBQColumnBlock347 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock347_checked depthFiveADPBQColumnBlock347_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
