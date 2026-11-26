module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart99
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions396 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock396 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock396 depthFiveADPBQColumnExceptions396

private theorem depthFiveADPBQColumnBlock396_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 396 depthFiveADMHQColumnBlock396 depthFiveADPBQColumnExceptions396 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock396_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 396 depthFiveADPBQColumnBlock396 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock396_checked depthFiveADPBQColumnBlock396_reuse

def depthFiveADPBQColumnExceptions397 : ADPBQColumnExceptions := [
  (50, [⟨0, 2472, 10, false, 1032⟩, ⟨1, 30842, 4, false, 1032⟩, ⟨2, 17352, 7, false, 1032⟩, ⟨4, 19508, 7, false, 1052⟩, ⟨5, 26234, 6, true, 1412⟩, ⟨6, 31634, 4, false, 1052⟩, ⟨7, 26226, 14, false, 1052⟩, ⟨8, 4988, 10, false, 1052⟩, ⟨10, 4922, 4, false, 290⟩, ⟨11, 30908, 2, true, 1412⟩, ⟨12, 17298, 7, false, 290⟩, ⟨14, 19442, 8, false, 786⟩, ⟨15, 2418, 1, false, 1338⟩, ⟨28, 31032, 3, true, 68⟩, ⟨35, 4988, 10, false, 1052⟩, ⟨40, 30908, 2, true, 1412⟩, ⟨42, 30908, 2, true, 1412⟩, ⟨60, 17298, 7, false, 290⟩, ⟨64, 25922, 15, false, 290⟩, ⟨68, 30330, 12, false, 290⟩, ⟨78, 17946, 14, true, 1412⟩, ⟨101, 3569, 0, false, 3569⟩])
]

def depthFiveADPBQColumnBlock397 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock397 depthFiveADPBQColumnExceptions397

private theorem depthFiveADPBQColumnBlock397_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 397 depthFiveADMHQColumnBlock397 depthFiveADPBQColumnExceptions397 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock397_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 397 depthFiveADPBQColumnBlock397 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock397_checked depthFiveADPBQColumnBlock397_reuse

def depthFiveADPBQColumnExceptions398 : ADPBQColumnExceptions := [
  (40, [⟨0, 2418, 1, false, 1338⟩, ⟨1, 30908, 2, true, 1412⟩, ⟨2, 17298, 7, false, 290⟩, ⟨3, 25512, 2, false, 2762⟩, ⟨4, 19442, 8, false, 786⟩, ⟨5, 26226, 14, false, 1052⟩, ⟨7, 26234, 6, true, 1412⟩, ⟨8, 4922, 4, false, 290⟩, ⟨9, 31634, 4, false, 1052⟩, ⟨10, 4988, 10, false, 1052⟩, ⟨12, 17352, 7, false, 1032⟩, ⟨14, 19508, 7, false, 1052⟩, ⟨15, 2472, 10, false, 1032⟩, ⟨19, 30908, 2, true, 1412⟩, ⟨23, 31032, 3, true, 68⟩, ⟨24, 30908, 2, true, 1412⟩, ⟨32, 17298, 7, false, 290⟩, ⟨37, 19442, 8, false, 786⟩, ⟨45, 4988, 10, false, 1052⟩, ⟨50, 30330, 12, false, 290⟩, ⟨52, 17946, 14, true, 1412⟩, ⟨120, 36696, 8, true, 41⟩])
]

def depthFiveADPBQColumnBlock398 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock398 depthFiveADPBQColumnExceptions398

private theorem depthFiveADPBQColumnBlock398_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 398 depthFiveADMHQColumnBlock398 depthFiveADPBQColumnExceptions398 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock398_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 398 depthFiveADPBQColumnBlock398 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock398_checked depthFiveADPBQColumnBlock398_reuse

def depthFiveADPBQColumnExceptions399 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock399 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock399 depthFiveADPBQColumnExceptions399

private theorem depthFiveADPBQColumnBlock399_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 399 depthFiveADMHQColumnBlock399 depthFiveADPBQColumnExceptions399 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock399_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 399 depthFiveADPBQColumnBlock399 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock399_checked depthFiveADPBQColumnBlock399_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
