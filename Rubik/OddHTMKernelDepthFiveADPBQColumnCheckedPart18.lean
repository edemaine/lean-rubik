module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart18
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions72 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock72 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock72 depthFiveADPBQColumnExceptions72

private theorem depthFiveADPBQColumnBlock72_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 72 depthFiveADMHQColumnBlock72 depthFiveADPBQColumnExceptions72 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock72_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 72 depthFiveADPBQColumnBlock72 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock72_checked depthFiveADPBQColumnBlock72_reuse

def depthFiveADPBQColumnExceptions73 : ADPBQColumnExceptions := [
  (55, [⟨0, 26331, 8, false, 957⟩, ⟨3, 4727, 10, false, 2589⟩, ⟨4, 30379, 12, true, 350⟩, ⟨5, 15513, 11, false, 1127⟩, ⟨6, 17872, 14, true, 6440⟩, ⟨9, 15708, 2, false, 147⟩, ⟨12, 29641, 8, true, 2329⟩, ⟨13, 1113, 0, false, 1113⟩, ⟨14, 32541, 13, false, 5369⟩, ⟨16, 4727, 10, false, 2589⟩, ⟨61, 15708, 2, false, 147⟩])
]

def depthFiveADPBQColumnBlock73 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock73 depthFiveADPBQColumnExceptions73

private theorem depthFiveADPBQColumnBlock73_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 73 depthFiveADMHQColumnBlock73 depthFiveADPBQColumnExceptions73 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock73_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 73 depthFiveADPBQColumnBlock73 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock73_checked depthFiveADPBQColumnBlock73_reuse

def depthFiveADPBQColumnExceptions74 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock74 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock74 depthFiveADPBQColumnExceptions74

private theorem depthFiveADPBQColumnBlock74_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 74 depthFiveADMHQColumnBlock74 depthFiveADPBQColumnExceptions74 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock74_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 74 depthFiveADPBQColumnBlock74 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock74_checked depthFiveADPBQColumnBlock74_reuse

def depthFiveADPBQColumnExceptions75 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock75 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock75 depthFiveADPBQColumnExceptions75

private theorem depthFiveADPBQColumnBlock75_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 75 depthFiveADMHQColumnBlock75 depthFiveADPBQColumnExceptions75 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock75_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 75 depthFiveADPBQColumnBlock75 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock75_checked depthFiveADPBQColumnBlock75_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
