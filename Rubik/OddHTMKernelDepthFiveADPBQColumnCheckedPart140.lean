module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart140
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions560 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock560 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock560 depthFiveADPBQColumnExceptions560

private theorem depthFiveADPBQColumnBlock560_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 560 depthFiveADMHQColumnBlock560 depthFiveADPBQColumnExceptions560 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock560_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 560 depthFiveADPBQColumnBlock560 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock560_checked depthFiveADPBQColumnBlock560_reuse

def depthFiveADPBQColumnExceptions561 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock561 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock561 depthFiveADPBQColumnExceptions561

private theorem depthFiveADPBQColumnBlock561_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 561 depthFiveADMHQColumnBlock561 depthFiveADPBQColumnExceptions561 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock561_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 561 depthFiveADPBQColumnBlock561 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock561_checked depthFiveADPBQColumnBlock561_reuse

def depthFiveADPBQColumnExceptions562 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock562 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock562 depthFiveADPBQColumnExceptions562

private theorem depthFiveADPBQColumnBlock562_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 562 depthFiveADMHQColumnBlock562 depthFiveADPBQColumnExceptions562 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock562_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 562 depthFiveADPBQColumnBlock562 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock562_checked depthFiveADPBQColumnBlock562_reuse

def depthFiveADPBQColumnExceptions563 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock563 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock563 depthFiveADPBQColumnExceptions563

private theorem depthFiveADPBQColumnBlock563_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 563 depthFiveADMHQColumnBlock563 depthFiveADPBQColumnExceptions563 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock563_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 563 depthFiveADPBQColumnBlock563 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock563_checked depthFiveADPBQColumnBlock563_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
