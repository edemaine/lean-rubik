module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart143
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions572 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock572 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock572 depthFiveADPBQColumnExceptions572

private theorem depthFiveADPBQColumnBlock572_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 572 depthFiveADMHQColumnBlock572 depthFiveADPBQColumnExceptions572 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock572_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 572 depthFiveADPBQColumnBlock572 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock572_checked depthFiveADPBQColumnBlock572_reuse

def depthFiveADPBQColumnExceptions573 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock573 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock573 depthFiveADPBQColumnExceptions573

private theorem depthFiveADPBQColumnBlock573_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 573 depthFiveADMHQColumnBlock573 depthFiveADPBQColumnExceptions573 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock573_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 573 depthFiveADPBQColumnBlock573 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock573_checked depthFiveADPBQColumnBlock573_reuse

def depthFiveADPBQColumnExceptions574 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock574 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock574 depthFiveADPBQColumnExceptions574

private theorem depthFiveADPBQColumnBlock574_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 574 depthFiveADMHQColumnBlock574 depthFiveADPBQColumnExceptions574 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock574_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 574 depthFiveADPBQColumnBlock574 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock574_checked depthFiveADPBQColumnBlock574_reuse

def depthFiveADPBQColumnExceptions575 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock575 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock575 depthFiveADPBQColumnExceptions575

private theorem depthFiveADPBQColumnBlock575_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 575 depthFiveADMHQColumnBlock575 depthFiveADPBQColumnExceptions575 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock575_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 575 depthFiveADPBQColumnBlock575 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock575_checked depthFiveADPBQColumnBlock575_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
