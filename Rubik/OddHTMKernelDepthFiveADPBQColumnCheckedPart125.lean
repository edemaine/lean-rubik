module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart125
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions500 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock500 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock500 depthFiveADPBQColumnExceptions500

private theorem depthFiveADPBQColumnBlock500_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 500 depthFiveADMHQColumnBlock500 depthFiveADPBQColumnExceptions500 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock500_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 500 depthFiveADPBQColumnBlock500 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock500_checked depthFiveADPBQColumnBlock500_reuse

def depthFiveADPBQColumnExceptions501 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock501 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock501 depthFiveADPBQColumnExceptions501

private theorem depthFiveADPBQColumnBlock501_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 501 depthFiveADMHQColumnBlock501 depthFiveADPBQColumnExceptions501 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock501_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 501 depthFiveADPBQColumnBlock501 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock501_checked depthFiveADPBQColumnBlock501_reuse

def depthFiveADPBQColumnExceptions502 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock502 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock502 depthFiveADPBQColumnExceptions502

private theorem depthFiveADPBQColumnBlock502_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 502 depthFiveADMHQColumnBlock502 depthFiveADPBQColumnExceptions502 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock502_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 502 depthFiveADPBQColumnBlock502 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock502_checked depthFiveADPBQColumnBlock502_reuse

def depthFiveADPBQColumnExceptions503 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock503 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock503 depthFiveADPBQColumnExceptions503

private theorem depthFiveADPBQColumnBlock503_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 503 depthFiveADMHQColumnBlock503 depthFiveADPBQColumnExceptions503 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock503_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 503 depthFiveADPBQColumnBlock503 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock503_checked depthFiveADPBQColumnBlock503_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
