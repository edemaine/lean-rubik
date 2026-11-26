module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart110
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions440 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock440 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock440 depthFiveADPBQColumnExceptions440

private theorem depthFiveADPBQColumnBlock440_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 440 depthFiveADMHQColumnBlock440 depthFiveADPBQColumnExceptions440 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock440_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 440 depthFiveADPBQColumnBlock440 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock440_checked depthFiveADPBQColumnBlock440_reuse

def depthFiveADPBQColumnExceptions441 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock441 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock441 depthFiveADPBQColumnExceptions441

private theorem depthFiveADPBQColumnBlock441_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 441 depthFiveADMHQColumnBlock441 depthFiveADPBQColumnExceptions441 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock441_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 441 depthFiveADPBQColumnBlock441 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock441_checked depthFiveADPBQColumnBlock441_reuse

def depthFiveADPBQColumnExceptions442 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock442 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock442 depthFiveADPBQColumnExceptions442

private theorem depthFiveADPBQColumnBlock442_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 442 depthFiveADMHQColumnBlock442 depthFiveADPBQColumnExceptions442 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock442_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 442 depthFiveADPBQColumnBlock442 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock442_checked depthFiveADPBQColumnBlock442_reuse

def depthFiveADPBQColumnExceptions443 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock443 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock443 depthFiveADPBQColumnExceptions443

private theorem depthFiveADPBQColumnBlock443_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 443 depthFiveADMHQColumnBlock443 depthFiveADPBQColumnExceptions443 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock443_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 443 depthFiveADPBQColumnBlock443 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock443_checked depthFiveADPBQColumnBlock443_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
