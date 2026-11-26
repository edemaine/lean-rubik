module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart34
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions136 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock136 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock136 depthFiveADPBQColumnExceptions136

private theorem depthFiveADPBQColumnBlock136_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 136 depthFiveADMHQColumnBlock136 depthFiveADPBQColumnExceptions136 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock136_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 136 depthFiveADPBQColumnBlock136 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock136_checked depthFiveADPBQColumnBlock136_reuse

def depthFiveADPBQColumnExceptions137 : ADPBQColumnExceptions := [
  (27, [⟨0, 22083, 4, true, 5200⟩, ⟨1, 8151, 3, false, 6959⟩, ⟨2, 22887, 5, false, 6959⟩, ⟨3, 8795, 8, false, 6993⟩, ⟨4, 40019, 9, false, 6993⟩, ⟨5, 11313, 11, false, 6959⟩, ⟨6, 13070, 6, true, 5200⟩, ⟨7, 13714, 8, false, 6948⟩, ⟨8, 37099, 9, false, 6948⟩, ⟨9, 11268, 15, true, 5200⟩, ⟨10, 38351, 13, false, 6959⟩, ⟨12, 24028, 1, false, 6948⟩, ⟨13, 6993, 0, false, 6993⟩, ⟨14, 38879, 1, false, 6993⟩, ⟨15, 23956, 10, true, 5200⟩, ⟨34, 22083, 4, true, 5200⟩, ⟨77, 23956, 10, true, 5200⟩, ⟨98, 21121, 1, true, 1422⟩, ⟨101, 25787, 2, false, 927⟩, ⟨107, 29392, 6, true, 6416⟩, ⟨112, 4731, 4, true, 359⟩, ⟨114, 15989, 9, false, 5849⟩, ⟨119, 574, 0, true, 202⟩, ⟨120, 10653, 2, false, 999⟩]),
  (31, [⟨0, 22090, 14, true, 5200⟩, ⟨1, 8147, 9, false, 6959⟩, ⟨2, 22883, 8, false, 6959⟩, ⟨3, 8799, 5, false, 6993⟩, ⟨5, 11308, 11, false, 6948⟩, ⟨6, 13075, 12, true, 5200⟩, ⟨8, 37094, 3, false, 6948⟩, ⟨10, 38340, 13, false, 6948⟩, ⟨11, 6959, 0, false, 6959⟩, ⟨12, 24033, 1, false, 6959⟩, ⟨13, 6988, 7, true, 5200⟩, ⟨14, 38868, 2, true, 5200⟩, ⟨15, 23961, 13, false, 6993⟩, ⟨24, 8147, 9, false, 6959⟩, ⟨57, 13075, 12, true, 5200⟩, ⟨66, 38868, 2, true, 5200⟩, ⟨101, 25791, 11, false, 2747⟩, ⟨103, 19843, 5, true, 9747⟩, ⟨114, 15997, 12, true, 1259⟩, ⟨117, 18640, 12, true, 6416⟩, ⟨119, 560, 0, true, 182⟩])
]

def depthFiveADPBQColumnBlock137 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock137 depthFiveADPBQColumnExceptions137

private theorem depthFiveADPBQColumnBlock137_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 137 depthFiveADMHQColumnBlock137 depthFiveADPBQColumnExceptions137 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock137_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 137 depthFiveADPBQColumnBlock137 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock137_checked depthFiveADPBQColumnBlock137_reuse

def depthFiveADPBQColumnExceptions138 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock138 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock138 depthFiveADPBQColumnExceptions138

private theorem depthFiveADPBQColumnBlock138_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 138 depthFiveADMHQColumnBlock138 depthFiveADPBQColumnExceptions138 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock138_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 138 depthFiveADPBQColumnBlock138 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock138_checked depthFiveADPBQColumnBlock138_reuse

def depthFiveADPBQColumnExceptions139 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock139 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock139 depthFiveADPBQColumnExceptions139

private theorem depthFiveADPBQColumnBlock139_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 139 depthFiveADMHQColumnBlock139 depthFiveADPBQColumnExceptions139 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock139_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 139 depthFiveADPBQColumnBlock139 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock139_checked depthFiveADPBQColumnBlock139_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
