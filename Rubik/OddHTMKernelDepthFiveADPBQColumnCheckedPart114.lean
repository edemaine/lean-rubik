module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart114
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions456 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock456 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock456 depthFiveADPBQColumnExceptions456

private theorem depthFiveADPBQColumnBlock456_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 456 depthFiveADMHQColumnBlock456 depthFiveADPBQColumnExceptions456 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock456_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 456 depthFiveADPBQColumnBlock456 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock456_checked depthFiveADPBQColumnBlock456_reuse

def depthFiveADPBQColumnExceptions457 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock457 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock457 depthFiveADPBQColumnExceptions457

private theorem depthFiveADPBQColumnBlock457_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 457 depthFiveADMHQColumnBlock457 depthFiveADPBQColumnExceptions457 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock457_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 457 depthFiveADPBQColumnBlock457 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock457_checked depthFiveADPBQColumnBlock457_reuse

def depthFiveADPBQColumnExceptions458 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock458 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock458 depthFiveADPBQColumnExceptions458

private theorem depthFiveADPBQColumnBlock458_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 458 depthFiveADMHQColumnBlock458 depthFiveADPBQColumnExceptions458 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock458_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 458 depthFiveADPBQColumnBlock458 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock458_checked depthFiveADPBQColumnBlock458_reuse

def depthFiveADPBQColumnExceptions459 : ADPBQColumnExceptions := [
  (60, [⟨0, 1440, 4, false, 4⟩, ⟨1, 33465, 2, false, 7415⟩, ⟨2, 16680, 3, false, 9⟩, ⟨3, 29436, 4, false, 28036⟩, ⟨4, 16700, 1, false, 5900⟩, ⟨5, 28470, 9, false, 297⟩, ⟨6, 33460, 2, false, 5900⟩, ⟨7, 29447, 4, false, 17615⟩, ⟨8, 1460, 0, false, 1460⟩, ⟨9, 34433, 0, true, 6069⟩, ⟨10, 3188, 10, true, 1382⟩, ⟨11, 31796, 7, true, 1382⟩, ⟨12, 19417, 3, false, 297⟩, ⟨13, 26664, 5, true, 436⟩, ⟨14, 18285, 12, true, 6069⟩, ⟨15, 4272, 4, true, 436⟩, ⟨18, 2980, 7, false, 9⟩, ⟨22, 28470, 9, false, 297⟩, ⟨24, 33465, 2, false, 7415⟩, ⟨25, 29436, 4, false, 28036⟩, ⟨38, 31920, 6, false, 1460⟩, ⟨40, 31796, 7, true, 1382⟩, ⟨43, 3188, 10, true, 1382⟩, ⟨58, 18460, 4, true, 2241⟩, ⟨68, 32394, 3, true, 1387⟩, ⟨89, 29354, 4, true, 1186⟩])
]

def depthFiveADPBQColumnBlock459 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock459 depthFiveADPBQColumnExceptions459

private theorem depthFiveADPBQColumnBlock459_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 459 depthFiveADMHQColumnBlock459 depthFiveADPBQColumnExceptions459 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock459_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 459 depthFiveADPBQColumnBlock459 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock459_checked depthFiveADPBQColumnBlock459_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
