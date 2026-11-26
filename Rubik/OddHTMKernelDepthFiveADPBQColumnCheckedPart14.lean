module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart14
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions56 : ADPBQColumnExceptions := [
  (16, [⟨1, 2900, 13, true, 44⟩, ⟨2, 28773, 11, false, 7893⟩, ⟨3, 3600, 3, false, 24⟩, ⟨7, 19200, 3, true, 44⟩, ⟨8, 31977, 5, false, 7893⟩, ⟨9, 16869, 11, false, 6069⟩, ⟨10, 33129, 13, false, 345⟩, ⟨11, 1748, 10, true, 1376⟩, ⟨12, 29340, 6, true, 1376⟩, ⟨13, 2112, 4, false, 436⟩, ⟨14, 33561, 2, false, 6069⟩, ⟨15, 28812, 1, false, 436⟩, ⟨47, 26930, 9, true, 1381⟩])
]

def depthFiveADPBQColumnBlock56 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock56 depthFiveADPBQColumnExceptions56

private theorem depthFiveADPBQColumnBlock56_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 56 depthFiveADMHQColumnBlock56 depthFiveADPBQColumnExceptions56 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock56_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 56 depthFiveADPBQColumnBlock56 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock56_checked depthFiveADPBQColumnBlock56_reuse

def depthFiveADPBQColumnExceptions57 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock57 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock57 depthFiveADPBQColumnExceptions57

private theorem depthFiveADPBQColumnBlock57_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 57 depthFiveADMHQColumnBlock57 depthFiveADPBQColumnExceptions57 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock57_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 57 depthFiveADPBQColumnBlock57 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock57_checked depthFiveADPBQColumnBlock57_reuse

def depthFiveADPBQColumnExceptions58 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock58 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock58 depthFiveADPBQColumnExceptions58

private theorem depthFiveADPBQColumnBlock58_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 58 depthFiveADMHQColumnBlock58 depthFiveADPBQColumnExceptions58 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock58_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 58 depthFiveADPBQColumnBlock58 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock58_checked depthFiveADPBQColumnBlock58_reuse

def depthFiveADPBQColumnExceptions59 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock59 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock59 depthFiveADPBQColumnExceptions59

private theorem depthFiveADPBQColumnBlock59_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 59 depthFiveADMHQColumnBlock59 depthFiveADPBQColumnExceptions59 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock59_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 59 depthFiveADPBQColumnBlock59 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock59_checked depthFiveADPBQColumnBlock59_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
