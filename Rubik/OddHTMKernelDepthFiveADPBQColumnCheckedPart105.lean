module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart105
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions420 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock420 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock420 depthFiveADPBQColumnExceptions420

private theorem depthFiveADPBQColumnBlock420_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 420 depthFiveADMHQColumnBlock420 depthFiveADPBQColumnExceptions420 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock420_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 420 depthFiveADPBQColumnBlock420 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock420_checked depthFiveADPBQColumnBlock420_reuse

def depthFiveADPBQColumnExceptions421 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock421 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock421 depthFiveADPBQColumnExceptions421

private theorem depthFiveADPBQColumnBlock421_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 421 depthFiveADMHQColumnBlock421 depthFiveADPBQColumnExceptions421 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock421_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 421 depthFiveADPBQColumnBlock421 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock421_checked depthFiveADPBQColumnBlock421_reuse

def depthFiveADPBQColumnExceptions422 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock422 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock422 depthFiveADPBQColumnExceptions422

private theorem depthFiveADPBQColumnBlock422_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 422 depthFiveADMHQColumnBlock422 depthFiveADPBQColumnExceptions422 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock422_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 422 depthFiveADPBQColumnBlock422 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock422_checked depthFiveADPBQColumnBlock422_reuse

def depthFiveADPBQColumnExceptions423 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock423 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock423 depthFiveADPBQColumnExceptions423

private theorem depthFiveADPBQColumnBlock423_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 423 depthFiveADMHQColumnBlock423 depthFiveADPBQColumnExceptions423 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock423_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 423 depthFiveADPBQColumnBlock423 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock423_checked depthFiveADPBQColumnBlock423_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
