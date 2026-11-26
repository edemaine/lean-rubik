module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart50
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions200 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock200 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock200 depthFiveADPBQColumnExceptions200

private theorem depthFiveADPBQColumnBlock200_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 200 depthFiveADMHQColumnBlock200 depthFiveADPBQColumnExceptions200 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock200_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 200 depthFiveADPBQColumnBlock200 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock200_checked depthFiveADPBQColumnBlock200_reuse

def depthFiveADPBQColumnExceptions201 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock201 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock201 depthFiveADPBQColumnExceptions201

private theorem depthFiveADPBQColumnBlock201_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 201 depthFiveADMHQColumnBlock201 depthFiveADPBQColumnExceptions201 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock201_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 201 depthFiveADPBQColumnBlock201 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock201_checked depthFiveADPBQColumnBlock201_reuse

def depthFiveADPBQColumnExceptions202 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock202 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock202 depthFiveADPBQColumnExceptions202

private theorem depthFiveADPBQColumnBlock202_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 202 depthFiveADMHQColumnBlock202 depthFiveADPBQColumnExceptions202 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock202_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 202 depthFiveADPBQColumnBlock202 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock202_checked depthFiveADPBQColumnBlock202_reuse

def depthFiveADPBQColumnExceptions203 : ADPBQColumnExceptions := [
  (32, [⟨1, 13759, 3, true, 5200⟩, ⟨2, 37127, 12, false, 6993⟩, ⟨3, 13024, 2, false, 6616⟩, ⟨4, 22180, 4, false, 5171⟩, ⟨5, 38299, 13, false, 5510⟩, ⟨6, 8767, 8, false, 5191⟩, ⟨7, 8056, 1, true, 5200⟩, ⟨8, 22917, 15, false, 6993⟩, ⟨9, 23883, 1, false, 5510⟩, ⟨10, 11382, 8, false, 5510⟩, ⟨11, 24087, 5, false, 6881⟩, ⟨12, 6881, 0, false, 6881⟩, ⟨13, 38819, 9, false, 6881⟩, ⟨14, 7062, 3, false, 5510⟩, ⟨15, 11201, 11, false, 6881⟩, ⟨19, 13759, 3, true, 5200⟩, ⟨21, 37127, 12, false, 6993⟩, ⟨44, 23609, 2, false, 6993⟩, ⟨49, 6707, 11, true, 6635⟩, ⟨56, 11027, 9, false, 7047⟩, ⟨80, 24102, 6, false, 5429⟩, ⟨89, 38316, 2, false, 5429⟩])
]

def depthFiveADPBQColumnBlock203 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock203 depthFiveADPBQColumnExceptions203

private theorem depthFiveADPBQColumnBlock203_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 203 depthFiveADMHQColumnBlock203 depthFiveADPBQColumnExceptions203 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock203_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 203 depthFiveADPBQColumnBlock203 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock203_checked depthFiveADPBQColumnBlock203_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
