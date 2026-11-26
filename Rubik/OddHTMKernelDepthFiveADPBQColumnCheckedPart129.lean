module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart129
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions516 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock516 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock516 depthFiveADPBQColumnExceptions516

private theorem depthFiveADPBQColumnBlock516_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 516 depthFiveADMHQColumnBlock516 depthFiveADPBQColumnExceptions516 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock516_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 516 depthFiveADPBQColumnBlock516 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock516_checked depthFiveADPBQColumnBlock516_reuse

def depthFiveADPBQColumnExceptions517 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock517 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock517 depthFiveADPBQColumnExceptions517

private theorem depthFiveADPBQColumnBlock517_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 517 depthFiveADMHQColumnBlock517 depthFiveADPBQColumnExceptions517 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock517_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 517 depthFiveADPBQColumnBlock517 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock517_checked depthFiveADPBQColumnBlock517_reuse

def depthFiveADPBQColumnExceptions518 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock518 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock518 depthFiveADPBQColumnExceptions518

private theorem depthFiveADPBQColumnBlock518_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 518 depthFiveADMHQColumnBlock518 depthFiveADPBQColumnExceptions518 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock518_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 518 depthFiveADPBQColumnBlock518 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock518_checked depthFiveADPBQColumnBlock518_reuse

def depthFiveADPBQColumnExceptions519 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock519 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock519 depthFiveADPBQColumnExceptions519

private theorem depthFiveADPBQColumnBlock519_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 519 depthFiveADMHQColumnBlock519 depthFiveADPBQColumnExceptions519 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock519_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 519 depthFiveADPBQColumnBlock519 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock519_checked depthFiveADPBQColumnBlock519_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
