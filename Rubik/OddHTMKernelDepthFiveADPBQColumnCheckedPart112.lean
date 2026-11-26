module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart112
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions448 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock448 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock448 depthFiveADPBQColumnExceptions448

private theorem depthFiveADPBQColumnBlock448_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 448 depthFiveADMHQColumnBlock448 depthFiveADPBQColumnExceptions448 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock448_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 448 depthFiveADPBQColumnBlock448 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock448_checked depthFiveADPBQColumnBlock448_reuse

def depthFiveADPBQColumnExceptions449 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock449 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock449 depthFiveADPBQColumnExceptions449

private theorem depthFiveADPBQColumnBlock449_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 449 depthFiveADMHQColumnBlock449 depthFiveADPBQColumnExceptions449 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock449_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 449 depthFiveADPBQColumnBlock449 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock449_checked depthFiveADPBQColumnBlock449_reuse

def depthFiveADPBQColumnExceptions450 : ADPBQColumnExceptions := [
  (12, [⟨0, 2112, 4, false, 436⟩, ⟨1, 33129, 13, false, 345⟩, ⟨2, 17233, 3, false, 345⟩, ⟨3, 28812, 1, false, 436⟩, ⟨4, 16869, 11, false, 6069⟩, ⟨5, 28773, 11, false, 7893⟩, ⟨6, 33561, 2, false, 6069⟩, ⟨7, 29340, 6, true, 1376⟩, ⟨8, 1748, 10, true, 1376⟩, ⟨10, 2900, 13, true, 44⟩, ⟨11, 31977, 5, false, 7893⟩, ⟨12, 19200, 3, true, 44⟩, ⟨13, 27324, 2, false, 12916⟩, ⟨28, 32370, 3, true, 1376⟩, ⟨112, 25129, 4, false, 5228⟩])
]

def depthFiveADPBQColumnBlock450 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock450 depthFiveADPBQColumnExceptions450

private theorem depthFiveADPBQColumnBlock450_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 450 depthFiveADMHQColumnBlock450 depthFiveADPBQColumnExceptions450 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock450_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 450 depthFiveADPBQColumnBlock450 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock450_checked depthFiveADPBQColumnBlock450_reuse

def depthFiveADPBQColumnExceptions451 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock451 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock451 depthFiveADPBQColumnExceptions451

private theorem depthFiveADPBQColumnBlock451_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 451 depthFiveADMHQColumnBlock451 depthFiveADPBQColumnExceptions451 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock451_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 451 depthFiveADPBQColumnBlock451 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock451_checked depthFiveADPBQColumnBlock451_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
