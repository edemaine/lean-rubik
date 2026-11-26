module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart120
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions480 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock480 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock480 depthFiveADPBQColumnExceptions480

private theorem depthFiveADPBQColumnBlock480_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 480 depthFiveADMHQColumnBlock480 depthFiveADPBQColumnExceptions480 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock480_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 480 depthFiveADPBQColumnBlock480 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock480_checked depthFiveADPBQColumnBlock480_reuse

def depthFiveADPBQColumnExceptions481 : ADPBQColumnExceptions := [
  (58, [⟨0, 17352, 7, false, 1032⟩, ⟨1, 25458, 14, false, 1032⟩, ⟨2, 2472, 10, false, 1032⟩, ⟨3, 30842, 4, false, 1032⟩, ⟨4, 4988, 10, false, 1052⟩, ⟨5, 794, 10, false, 290⟩, ⟨7, 31634, 4, false, 1052⟩, ⟨8, 19508, 7, false, 1052⟩, ⟨9, 786, 0, false, 786⟩, ⟨10, 29780, 15, true, 1412⟩, ⟨11, 15186, 14, false, 290⟩, ⟨12, 33090, 12, true, 1412⟩, ⟨13, 15194, 9, false, 1338⟩, ⟨15, 33000, 12, false, 2762⟩, ⟨20, 620, 11, true, 68⟩, ⟨22, 794, 10, false, 290⟩, ⟨38, 16080, 9, true, 68⟩, ⟨42, 15186, 14, false, 290⟩, ⟨47, 15738, 2, false, 290⟩, ⟨51, 31634, 4, false, 1052⟩, ⟨65, 786, 0, false, 786⟩, ⟨79, 32468, 7, true, 1412⟩, ⟨103, 37368, 14, false, 1467⟩])
]

def depthFiveADPBQColumnBlock481 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock481 depthFiveADPBQColumnExceptions481

private theorem depthFiveADPBQColumnBlock481_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 481 depthFiveADMHQColumnBlock481 depthFiveADPBQColumnExceptions481 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock481_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 481 depthFiveADPBQColumnBlock481 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock481_checked depthFiveADPBQColumnBlock481_reuse

def depthFiveADPBQColumnExceptions482 : ADPBQColumnExceptions := [
  (10, [⟨0, 17372, 13, true, 1388⟩, ⟨1, 25442, 15, false, 68⟩, ⟨2, 2492, 0, true, 1388⟩, ⟨3, 30858, 2, false, 68⟩, ⟨4, 4968, 4, false, 68⟩, ⟨5, 810, 0, false, 810⟩, ⟨6, 26210, 9, true, 1388⟩, ⟨7, 31650, 3, true, 1388⟩, ⟨8, 19488, 14, false, 68⟩, ⟨9, 770, 10, true, 290⟩, ⟨10, 29760, 14, false, 810⟩, ⟨11, 15170, 6, false, 978⟩, ⟨14, 29826, 14, false, 1412⟩, ⟨17, 17372, 13, true, 1388⟩, ⟨19, 25442, 15, false, 68⟩, ⟨20, 600, 2, false, 72⟩, ⟨34, 17372, 13, true, 1388⟩, ⟨101, 8112, 8, false, 2647⟩])
]

def depthFiveADPBQColumnBlock482 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock482 depthFiveADPBQColumnExceptions482

private theorem depthFiveADPBQColumnBlock482_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 482 depthFiveADMHQColumnBlock482 depthFiveADPBQColumnExceptions482 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock482_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 482 depthFiveADPBQColumnBlock482 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock482_checked depthFiveADPBQColumnBlock482_reuse

def depthFiveADPBQColumnExceptions483 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock483 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock483 depthFiveADPBQColumnExceptions483

private theorem depthFiveADPBQColumnBlock483_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 483 depthFiveADMHQColumnBlock483 depthFiveADPBQColumnExceptions483 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock483_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 483 depthFiveADPBQColumnBlock483 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock483_checked depthFiveADPBQColumnBlock483_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
