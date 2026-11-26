module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart157
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions628 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock628 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock628 depthFiveADPBQColumnExceptions628

private theorem depthFiveADPBQColumnBlock628_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 628 depthFiveADMHQColumnBlock628 depthFiveADPBQColumnExceptions628 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock628_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 628 depthFiveADPBQColumnBlock628 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock628_checked depthFiveADPBQColumnBlock628_reuse

def depthFiveADPBQColumnExceptions629 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock629 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock629 depthFiveADPBQColumnExceptions629

private theorem depthFiveADPBQColumnBlock629_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 629 depthFiveADMHQColumnBlock629 depthFiveADPBQColumnExceptions629 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock629_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 629 depthFiveADPBQColumnBlock629 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock629_checked depthFiveADPBQColumnBlock629_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
