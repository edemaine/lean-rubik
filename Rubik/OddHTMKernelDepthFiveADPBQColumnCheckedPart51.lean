module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart51
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions204 : ADPBQColumnExceptions := [
  (14, [⟨0, 40019, 9, false, 6993⟩, ⟨2, 37099, 9, false, 6948⟩, ⟨3, 13070, 6, true, 5200⟩, ⟨4, 22083, 4, true, 5200⟩, ⟨5, 38351, 13, false, 6959⟩, ⟨6, 8795, 8, false, 6993⟩, ⟨7, 8151, 3, false, 6959⟩, ⟨8, 22887, 5, false, 6959⟩, ⟨9, 23956, 10, true, 5200⟩, ⟨10, 11313, 11, false, 6959⟩, ⟨11, 24028, 1, false, 6948⟩, ⟨14, 6993, 0, false, 6993⟩, ⟨15, 11268, 15, true, 5200⟩, ⟨16, 13070, 6, true, 5200⟩, ⟨34, 40019, 9, false, 6993⟩, ⟨37, 22083, 4, true, 5200⟩, ⟨69, 11268, 15, true, 5200⟩, ⟨98, 35820, 2, false, 747⟩, ⟨101, 22325, 13, true, 202⟩, ⟨103, 14254, 3, false, 5849⟩, ⟨107, 21137, 15, false, 999⟩, ⟨114, 25791, 11, false, 2747⟩, ⟨117, 10638, 11, true, 1422⟩, ⟨119, 19843, 5, true, 9747⟩, ⟨120, 24863, 15, true, 1355⟩]),
  (19, [⟨0, 40023, 3, false, 6993⟩, ⟨1, 13707, 5, false, 6948⟩, ⟨3, 13075, 12, true, 5200⟩, ⟨4, 22090, 14, true, 5200⟩, ⟨6, 8799, 5, false, 6993⟩, ⟨7, 8147, 9, false, 6959⟩, ⟨8, 22883, 8, false, 6959⟩, ⟨9, 23961, 13, false, 6993⟩, ⟨10, 11308, 11, false, 6948⟩, ⟨11, 24033, 1, false, 6959⟩, ⟨12, 6959, 0, false, 6959⟩, ⟨13, 38868, 2, true, 5200⟩, ⟨14, 6988, 7, true, 5200⟩, ⟨27, 22090, 14, true, 5200⟩, ⟨66, 6988, 7, true, 5200⟩, ⟨101, 22333, 13, true, 182⟩, ⟨103, 14240, 6, true, 1259⟩, ⟨107, 21121, 1, true, 1422⟩, ⟨112, 7398, 9, true, 2359⟩, ⟨114, 25787, 2, false, 927⟩, ⟨115, 36657, 7, false, 14087⟩, ⟨119, 19838, 7, true, 7124⟩, ⟨120, 24852, 15, false, 747⟩])
]

def depthFiveADPBQColumnBlock204 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock204 depthFiveADPBQColumnExceptions204

private theorem depthFiveADPBQColumnBlock204_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 204 depthFiveADMHQColumnBlock204 depthFiveADPBQColumnExceptions204 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock204_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 204 depthFiveADPBQColumnBlock204 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock204_checked depthFiveADPBQColumnBlock204_reuse

def depthFiveADPBQColumnExceptions205 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock205 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock205 depthFiveADPBQColumnExceptions205

private theorem depthFiveADPBQColumnBlock205_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 205 depthFiveADMHQColumnBlock205 depthFiveADPBQColumnExceptions205 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock205_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 205 depthFiveADPBQColumnBlock205 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock205_checked depthFiveADPBQColumnBlock205_reuse

def depthFiveADPBQColumnExceptions206 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock206 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock206 depthFiveADPBQColumnExceptions206

private theorem depthFiveADPBQColumnBlock206_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 206 depthFiveADMHQColumnBlock206 depthFiveADPBQColumnExceptions206 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock206_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 206 depthFiveADPBQColumnBlock206 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock206_checked depthFiveADPBQColumnBlock206_reuse

def depthFiveADPBQColumnExceptions207 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock207 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock207 depthFiveADPBQColumnExceptions207

private theorem depthFiveADPBQColumnBlock207_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 207 depthFiveADMHQColumnBlock207 depthFiveADPBQColumnExceptions207 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock207_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 207 depthFiveADPBQColumnBlock207 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock207_checked depthFiveADPBQColumnBlock207_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
