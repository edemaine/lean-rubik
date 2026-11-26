module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart142
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions568 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock568 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock568 depthFiveADPBQColumnExceptions568

private theorem depthFiveADPBQColumnBlock568_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 568 depthFiveADMHQColumnBlock568 depthFiveADPBQColumnExceptions568 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock568_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 568 depthFiveADPBQColumnBlock568 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock568_checked depthFiveADPBQColumnBlock568_reuse

def depthFiveADPBQColumnExceptions569 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock569 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock569 depthFiveADPBQColumnExceptions569

private theorem depthFiveADPBQColumnBlock569_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 569 depthFiveADMHQColumnBlock569 depthFiveADPBQColumnExceptions569 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock569_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 569 depthFiveADPBQColumnBlock569 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock569_checked depthFiveADPBQColumnBlock569_reuse

def depthFiveADPBQColumnExceptions570 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock570 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock570 depthFiveADPBQColumnExceptions570

private theorem depthFiveADPBQColumnBlock570_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 570 depthFiveADMHQColumnBlock570 depthFiveADPBQColumnExceptions570 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock570_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 570 depthFiveADPBQColumnBlock570 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock570_checked depthFiveADPBQColumnBlock570_reuse

def depthFiveADPBQColumnExceptions571 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock571 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock571 depthFiveADPBQColumnExceptions571

private theorem depthFiveADPBQColumnBlock571_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 571 depthFiveADMHQColumnBlock571 depthFiveADPBQColumnExceptions571 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock571_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 571 depthFiveADPBQColumnBlock571 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock571_checked depthFiveADPBQColumnBlock571_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
