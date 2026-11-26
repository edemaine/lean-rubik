module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart124
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions496 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock496 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock496 depthFiveADPBQColumnExceptions496

private theorem depthFiveADPBQColumnBlock496_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 496 depthFiveADMHQColumnBlock496 depthFiveADPBQColumnExceptions496 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock496_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 496 depthFiveADPBQColumnBlock496 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock496_checked depthFiveADPBQColumnBlock496_reuse

def depthFiveADPBQColumnExceptions497 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock497 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock497 depthFiveADPBQColumnExceptions497

private theorem depthFiveADPBQColumnBlock497_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 497 depthFiveADMHQColumnBlock497 depthFiveADPBQColumnExceptions497 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock497_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 497 depthFiveADPBQColumnBlock497 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock497_checked depthFiveADPBQColumnBlock497_reuse

def depthFiveADPBQColumnExceptions498 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock498 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock498 depthFiveADPBQColumnExceptions498

private theorem depthFiveADPBQColumnBlock498_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 498 depthFiveADMHQColumnBlock498 depthFiveADPBQColumnExceptions498 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock498_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 498 depthFiveADPBQColumnBlock498 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock498_checked depthFiveADPBQColumnBlock498_reuse

def depthFiveADPBQColumnExceptions499 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock499 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock499 depthFiveADPBQColumnExceptions499

private theorem depthFiveADPBQColumnBlock499_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 499 depthFiveADMHQColumnBlock499 depthFiveADPBQColumnExceptions499 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock499_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 499 depthFiveADPBQColumnBlock499 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock499_checked depthFiveADPBQColumnBlock499_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
