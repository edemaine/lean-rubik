module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart28
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions112 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock112 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock112 depthFiveADPBQColumnExceptions112

private theorem depthFiveADPBQColumnBlock112_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 112 depthFiveADMHQColumnBlock112 depthFiveADPBQColumnExceptions112 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock112_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 112 depthFiveADPBQColumnBlock112 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock112_checked depthFiveADPBQColumnBlock112_reuse

def depthFiveADPBQColumnExceptions113 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock113 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock113 depthFiveADPBQColumnExceptions113

private theorem depthFiveADPBQColumnBlock113_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 113 depthFiveADMHQColumnBlock113 depthFiveADPBQColumnExceptions113 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock113_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 113 depthFiveADPBQColumnBlock113 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock113_checked depthFiveADPBQColumnBlock113_reuse

def depthFiveADPBQColumnExceptions114 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock114 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock114 depthFiveADPBQColumnExceptions114

private theorem depthFiveADPBQColumnBlock114_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 114 depthFiveADMHQColumnBlock114 depthFiveADPBQColumnExceptions114 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock114_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 114 depthFiveADPBQColumnBlock114 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock114_checked depthFiveADPBQColumnBlock114_reuse

def depthFiveADPBQColumnExceptions115 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock115 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock115 depthFiveADPBQColumnExceptions115

private theorem depthFiveADPBQColumnBlock115_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 115 depthFiveADMHQColumnBlock115 depthFiveADPBQColumnExceptions115 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock115_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 115 depthFiveADPBQColumnBlock115 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock115_checked depthFiveADPBQColumnBlock115_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
