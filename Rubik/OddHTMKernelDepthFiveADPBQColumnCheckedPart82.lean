module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart82
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions328 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock328 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock328 depthFiveADPBQColumnExceptions328

private theorem depthFiveADPBQColumnBlock328_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 328 depthFiveADMHQColumnBlock328 depthFiveADPBQColumnExceptions328 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock328_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 328 depthFiveADPBQColumnBlock328 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock328_checked depthFiveADPBQColumnBlock328_reuse

def depthFiveADPBQColumnExceptions329 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock329 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock329 depthFiveADPBQColumnExceptions329

private theorem depthFiveADPBQColumnBlock329_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 329 depthFiveADMHQColumnBlock329 depthFiveADPBQColumnExceptions329 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock329_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 329 depthFiveADPBQColumnBlock329 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock329_checked depthFiveADPBQColumnBlock329_reuse

def depthFiveADPBQColumnExceptions330 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock330 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock330 depthFiveADPBQColumnExceptions330

private theorem depthFiveADPBQColumnBlock330_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 330 depthFiveADMHQColumnBlock330 depthFiveADPBQColumnExceptions330 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock330_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 330 depthFiveADPBQColumnBlock330 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock330_checked depthFiveADPBQColumnBlock330_reuse

def depthFiveADPBQColumnExceptions331 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock331 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock331 depthFiveADPBQColumnExceptions331

private theorem depthFiveADPBQColumnBlock331_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 331 depthFiveADMHQColumnBlock331 depthFiveADPBQColumnExceptions331 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock331_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 331 depthFiveADPBQColumnBlock331 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock331_checked depthFiveADPBQColumnBlock331_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
