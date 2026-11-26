module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart141
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions564 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock564 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock564 depthFiveADPBQColumnExceptions564

private theorem depthFiveADPBQColumnBlock564_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 564 depthFiveADMHQColumnBlock564 depthFiveADPBQColumnExceptions564 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock564_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 564 depthFiveADPBQColumnBlock564 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock564_checked depthFiveADPBQColumnBlock564_reuse

def depthFiveADPBQColumnExceptions565 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock565 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock565 depthFiveADPBQColumnExceptions565

private theorem depthFiveADPBQColumnBlock565_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 565 depthFiveADMHQColumnBlock565 depthFiveADPBQColumnExceptions565 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock565_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 565 depthFiveADPBQColumnBlock565 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock565_checked depthFiveADPBQColumnBlock565_reuse

def depthFiveADPBQColumnExceptions566 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock566 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock566 depthFiveADPBQColumnExceptions566

private theorem depthFiveADPBQColumnBlock566_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 566 depthFiveADMHQColumnBlock566 depthFiveADPBQColumnExceptions566 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock566_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 566 depthFiveADPBQColumnBlock566 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock566_checked depthFiveADPBQColumnBlock566_reuse

def depthFiveADPBQColumnExceptions567 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock567 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock567 depthFiveADPBQColumnExceptions567

private theorem depthFiveADPBQColumnBlock567_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 567 depthFiveADMHQColumnBlock567 depthFiveADPBQColumnExceptions567 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock567_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 567 depthFiveADPBQColumnBlock567 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock567_checked depthFiveADPBQColumnBlock567_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
