module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart132
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions528 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock528 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock528 depthFiveADPBQColumnExceptions528

private theorem depthFiveADPBQColumnBlock528_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 528 depthFiveADMHQColumnBlock528 depthFiveADPBQColumnExceptions528 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock528_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 528 depthFiveADPBQColumnBlock528 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock528_checked depthFiveADPBQColumnBlock528_reuse

def depthFiveADPBQColumnExceptions529 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock529 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock529 depthFiveADPBQColumnExceptions529

private theorem depthFiveADPBQColumnBlock529_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 529 depthFiveADMHQColumnBlock529 depthFiveADPBQColumnExceptions529 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock529_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 529 depthFiveADPBQColumnBlock529 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock529_checked depthFiveADPBQColumnBlock529_reuse

def depthFiveADPBQColumnExceptions530 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock530 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock530 depthFiveADPBQColumnExceptions530

private theorem depthFiveADPBQColumnBlock530_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 530 depthFiveADMHQColumnBlock530 depthFiveADPBQColumnExceptions530 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock530_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 530 depthFiveADPBQColumnBlock530 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock530_checked depthFiveADPBQColumnBlock530_reuse

def depthFiveADPBQColumnExceptions531 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock531 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock531 depthFiveADPBQColumnExceptions531

private theorem depthFiveADPBQColumnBlock531_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 531 depthFiveADMHQColumnBlock531 depthFiveADPBQColumnExceptions531 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock531_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 531 depthFiveADPBQColumnBlock531 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock531_checked depthFiveADPBQColumnBlock531_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
