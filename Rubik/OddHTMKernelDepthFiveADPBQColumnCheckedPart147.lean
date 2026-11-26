module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart147
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions588 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock588 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock588 depthFiveADPBQColumnExceptions588

private theorem depthFiveADPBQColumnBlock588_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 588 depthFiveADMHQColumnBlock588 depthFiveADPBQColumnExceptions588 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock588_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 588 depthFiveADPBQColumnBlock588 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock588_checked depthFiveADPBQColumnBlock588_reuse

def depthFiveADPBQColumnExceptions589 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock589 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock589 depthFiveADPBQColumnExceptions589

private theorem depthFiveADPBQColumnBlock589_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 589 depthFiveADMHQColumnBlock589 depthFiveADPBQColumnExceptions589 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock589_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 589 depthFiveADPBQColumnBlock589 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock589_checked depthFiveADPBQColumnBlock589_reuse

def depthFiveADPBQColumnExceptions590 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock590 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock590 depthFiveADPBQColumnExceptions590

private theorem depthFiveADPBQColumnBlock590_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 590 depthFiveADMHQColumnBlock590 depthFiveADPBQColumnExceptions590 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock590_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 590 depthFiveADPBQColumnBlock590 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock590_checked depthFiveADPBQColumnBlock590_reuse

def depthFiveADPBQColumnExceptions591 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock591 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock591 depthFiveADPBQColumnExceptions591

private theorem depthFiveADPBQColumnBlock591_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 591 depthFiveADMHQColumnBlock591 depthFiveADPBQColumnExceptions591 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock591_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 591 depthFiveADPBQColumnBlock591 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock591_checked depthFiveADPBQColumnBlock591_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
