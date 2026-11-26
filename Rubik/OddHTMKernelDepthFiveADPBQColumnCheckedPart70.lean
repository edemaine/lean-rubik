module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart70
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions280 : ADPBQColumnExceptions := [
  (26, [⟨0, 30330, 12, false, 290⟩, ⟨3, 17946, 14, true, 1412⟩, ⟨4, 25922, 15, false, 290⟩, ⟨5, 32706, 12, false, 17900⟩, ⟨6, 4652, 10, true, 1412⟩, ⟨7, 2808, 10, false, 2762⟩, ⟨9, 30194, 4, true, 1412⟩, ⟨11, 29592, 4, false, 2762⟩, ⟨12, 1338, 0, false, 1338⟩, ⟨13, 32468, 7, true, 1412⟩, ⟨14, 962, 6, false, 290⟩, ⟨15, 15738, 2, false, 290⟩, ⟨23, 15792, 8, false, 330⟩, ⟨28, 330, 0, false, 330⟩, ⟨31, 650, 11, false, 330⟩, ⟨38, 330, 0, false, 330⟩, ⟨39, 32714, 9, false, 1028⟩, ⟨52, 35180, 1, false, 1028⟩, ⟨101, 34755, 4, false, 1197⟩, ⟨117, 38084, 6, false, 6797⟩, ⟨119, 31315, 12, true, 3767⟩]),
  (34, [⟨0, 30240, 12, false, 2⟩, ⟨1, 19746, 14, false, 1388⟩, ⟨2, 31032, 3, true, 68⟩, ⟨3, 17954, 0, false, 17954⟩, ⟨4, 25988, 1, false, 15932⟩, ⟨7, 2852, 10, false, 1388⟩, ⟨8, 25220, 1, true, 68⟩, ⟨10, 15428, 11, false, 1028⟩, ⟨11, 29538, 1, false, 330⟩, ⟨12, 1392, 3, false, 330⟩, ⟨13, 32402, 13, false, 330⟩, ⟨14, 1028, 0, false, 1028⟩, ⟨15, 15792, 8, false, 330⟩, ⟨23, 15738, 2, false, 290⟩, ⟨33, 15738, 2, false, 290⟩, ⟨41, 962, 6, false, 290⟩, ⟨45, 15428, 11, false, 1028⟩, ⟨47, 1338, 0, false, 1338⟩, ⟨51, 2852, 10, false, 1388⟩, ⟨83, 15186, 14, false, 290⟩])
]

def depthFiveADPBQColumnBlock280 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock280 depthFiveADPBQColumnExceptions280

private theorem depthFiveADPBQColumnBlock280_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 280 depthFiveADMHQColumnBlock280 depthFiveADPBQColumnExceptions280 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock280_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 280 depthFiveADPBQColumnBlock280 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock280_checked depthFiveADPBQColumnBlock280_reuse

def depthFiveADPBQColumnExceptions281 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock281 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock281 depthFiveADPBQColumnExceptions281

private theorem depthFiveADPBQColumnBlock281_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 281 depthFiveADMHQColumnBlock281 depthFiveADPBQColumnExceptions281 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock281_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 281 depthFiveADPBQColumnBlock281 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock281_checked depthFiveADPBQColumnBlock281_reuse

def depthFiveADPBQColumnExceptions282 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock282 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock282 depthFiveADPBQColumnExceptions282

private theorem depthFiveADPBQColumnBlock282_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 282 depthFiveADMHQColumnBlock282 depthFiveADPBQColumnExceptions282 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock282_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 282 depthFiveADPBQColumnBlock282 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock282_checked depthFiveADPBQColumnBlock282_reuse

def depthFiveADPBQColumnExceptions283 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock283 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock283 depthFiveADPBQColumnExceptions283

private theorem depthFiveADPBQColumnBlock283_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 283 depthFiveADMHQColumnBlock283 depthFiveADPBQColumnExceptions283 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock283_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 283 depthFiveADPBQColumnBlock283 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock283_checked depthFiveADPBQColumnBlock283_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
