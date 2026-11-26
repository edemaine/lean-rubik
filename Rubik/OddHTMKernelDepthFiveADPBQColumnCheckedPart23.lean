module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart23
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions92 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock92 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock92 depthFiveADPBQColumnExceptions92

private theorem depthFiveADPBQColumnBlock92_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 92 depthFiveADMHQColumnBlock92 depthFiveADPBQColumnExceptions92 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock92_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 92 depthFiveADPBQColumnBlock92 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock92_checked depthFiveADPBQColumnBlock92_reuse

def depthFiveADPBQColumnExceptions93 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock93 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock93 depthFiveADPBQColumnExceptions93

private theorem depthFiveADPBQColumnBlock93_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 93 depthFiveADMHQColumnBlock93 depthFiveADPBQColumnExceptions93 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock93_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 93 depthFiveADPBQColumnBlock93 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock93_checked depthFiveADPBQColumnBlock93_reuse

def depthFiveADPBQColumnExceptions94 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock94 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock94 depthFiveADPBQColumnExceptions94

private theorem depthFiveADPBQColumnBlock94_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 94 depthFiveADMHQColumnBlock94 depthFiveADPBQColumnExceptions94 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock94_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 94 depthFiveADPBQColumnBlock94 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock94_checked depthFiveADPBQColumnBlock94_reuse

def depthFiveADPBQColumnExceptions95 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock95 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock95 depthFiveADPBQColumnExceptions95

private theorem depthFiveADPBQColumnBlock95_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 95 depthFiveADMHQColumnBlock95 depthFiveADPBQColumnExceptions95 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock95_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 95 depthFiveADPBQColumnBlock95 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock95_checked depthFiveADPBQColumnBlock95_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
