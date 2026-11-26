module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart59
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions236 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock236 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock236 depthFiveADPBQColumnExceptions236

private theorem depthFiveADPBQColumnBlock236_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 236 depthFiveADMHQColumnBlock236 depthFiveADPBQColumnExceptions236 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock236_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 236 depthFiveADPBQColumnBlock236 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock236_checked depthFiveADPBQColumnBlock236_reuse

def depthFiveADPBQColumnExceptions237 : ADPBQColumnExceptions := [
  (26, [⟨0, 33000, 12, false, 2762⟩, ⟨1, 15186, 14, false, 290⟩, ⟨2, 33090, 12, true, 1412⟩, ⟨3, 15194, 9, false, 1338⟩, ⟨5, 31634, 4, false, 1052⟩, ⟨6, 786, 0, false, 786⟩, ⟨7, 794, 10, false, 290⟩, ⟨8, 29780, 15, true, 1412⟩, ⟨9, 26226, 14, false, 1052⟩, ⟨10, 19508, 7, false, 1052⟩, ⟨11, 25458, 14, false, 1032⟩, ⟨13, 30842, 4, false, 1032⟩, ⟨14, 4988, 10, false, 1052⟩, ⟨21, 33090, 12, true, 1412⟩, ⟨22, 31634, 4, false, 1052⟩, ⟨31, 962, 6, false, 290⟩, ⟨32, 33090, 12, true, 1412⟩, ⟨33, 16080, 9, true, 68⟩, ⟨41, 620, 11, true, 68⟩, ⟨58, 32468, 7, true, 1412⟩, ⟨75, 15738, 2, false, 290⟩, ⟨119, 34045, 3, true, 903⟩])
]

def depthFiveADPBQColumnBlock237 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock237 depthFiveADPBQColumnExceptions237

private theorem depthFiveADPBQColumnBlock237_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 237 depthFiveADMHQColumnBlock237 depthFiveADPBQColumnExceptions237 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock237_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 237 depthFiveADPBQColumnBlock237 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock237_checked depthFiveADPBQColumnBlock237_reuse

def depthFiveADPBQColumnExceptions238 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock238 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock238 depthFiveADPBQColumnExceptions238

private theorem depthFiveADPBQColumnBlock238_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 238 depthFiveADMHQColumnBlock238 depthFiveADPBQColumnExceptions238 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock238_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 238 depthFiveADPBQColumnBlock238 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock238_checked depthFiveADPBQColumnBlock238_reuse

def depthFiveADPBQColumnExceptions239 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock239 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock239 depthFiveADPBQColumnExceptions239

private theorem depthFiveADPBQColumnBlock239_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 239 depthFiveADMHQColumnBlock239 depthFiveADPBQColumnExceptions239 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock239_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 239 depthFiveADPBQColumnBlock239 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock239_checked depthFiveADPBQColumnBlock239_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
