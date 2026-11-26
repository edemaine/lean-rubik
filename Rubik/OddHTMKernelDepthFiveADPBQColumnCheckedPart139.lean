module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart139
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions556 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock556 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock556 depthFiveADPBQColumnExceptions556

private theorem depthFiveADPBQColumnBlock556_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 556 depthFiveADMHQColumnBlock556 depthFiveADPBQColumnExceptions556 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock556_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 556 depthFiveADPBQColumnBlock556 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock556_checked depthFiveADPBQColumnBlock556_reuse

def depthFiveADPBQColumnExceptions557 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock557 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock557 depthFiveADPBQColumnExceptions557

private theorem depthFiveADPBQColumnBlock557_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 557 depthFiveADMHQColumnBlock557 depthFiveADPBQColumnExceptions557 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock557_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 557 depthFiveADPBQColumnBlock557 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock557_checked depthFiveADPBQColumnBlock557_reuse

def depthFiveADPBQColumnExceptions558 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock558 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock558 depthFiveADPBQColumnExceptions558

private theorem depthFiveADPBQColumnBlock558_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 558 depthFiveADMHQColumnBlock558 depthFiveADPBQColumnExceptions558 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock558_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 558 depthFiveADPBQColumnBlock558 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock558_checked depthFiveADPBQColumnBlock558_reuse

def depthFiveADPBQColumnExceptions559 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock559 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock559 depthFiveADPBQColumnExceptions559

private theorem depthFiveADPBQColumnBlock559_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 559 depthFiveADMHQColumnBlock559 depthFiveADPBQColumnExceptions559 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock559_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 559 depthFiveADPBQColumnBlock559 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock559_checked depthFiveADPBQColumnBlock559_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
