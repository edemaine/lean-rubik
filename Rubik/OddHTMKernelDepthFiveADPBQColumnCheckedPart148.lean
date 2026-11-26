module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart148
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions592 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock592 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock592 depthFiveADPBQColumnExceptions592

private theorem depthFiveADPBQColumnBlock592_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 592 depthFiveADMHQColumnBlock592 depthFiveADPBQColumnExceptions592 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock592_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 592 depthFiveADPBQColumnBlock592 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock592_checked depthFiveADPBQColumnBlock592_reuse

def depthFiveADPBQColumnExceptions593 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock593 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock593 depthFiveADPBQColumnExceptions593

private theorem depthFiveADPBQColumnBlock593_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 593 depthFiveADMHQColumnBlock593 depthFiveADPBQColumnExceptions593 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock593_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 593 depthFiveADPBQColumnBlock593 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock593_checked depthFiveADPBQColumnBlock593_reuse

def depthFiveADPBQColumnExceptions594 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock594 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock594 depthFiveADPBQColumnExceptions594

private theorem depthFiveADPBQColumnBlock594_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 594 depthFiveADMHQColumnBlock594 depthFiveADPBQColumnExceptions594 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock594_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 594 depthFiveADPBQColumnBlock594 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock594_checked depthFiveADPBQColumnBlock594_reuse

def depthFiveADPBQColumnExceptions595 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock595 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock595 depthFiveADPBQColumnExceptions595

private theorem depthFiveADPBQColumnBlock595_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 595 depthFiveADMHQColumnBlock595 depthFiveADPBQColumnExceptions595 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock595_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 595 depthFiveADPBQColumnBlock595 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock595_checked depthFiveADPBQColumnBlock595_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
