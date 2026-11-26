module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart95
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions380 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock380 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock380 depthFiveADPBQColumnExceptions380

private theorem depthFiveADPBQColumnBlock380_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 380 depthFiveADMHQColumnBlock380 depthFiveADPBQColumnExceptions380 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock380_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 380 depthFiveADPBQColumnBlock380 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock380_checked depthFiveADPBQColumnBlock380_reuse

def depthFiveADPBQColumnExceptions381 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock381 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock381 depthFiveADPBQColumnExceptions381

private theorem depthFiveADPBQColumnBlock381_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 381 depthFiveADMHQColumnBlock381 depthFiveADPBQColumnExceptions381 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock381_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 381 depthFiveADPBQColumnBlock381 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock381_checked depthFiveADPBQColumnBlock381_reuse

def depthFiveADPBQColumnExceptions382 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock382 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock382 depthFiveADPBQColumnExceptions382

private theorem depthFiveADPBQColumnBlock382_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 382 depthFiveADMHQColumnBlock382 depthFiveADPBQColumnExceptions382 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock382_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 382 depthFiveADPBQColumnBlock382 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock382_checked depthFiveADPBQColumnBlock382_reuse

def depthFiveADPBQColumnExceptions383 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock383 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock383 depthFiveADPBQColumnExceptions383

private theorem depthFiveADPBQColumnBlock383_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 383 depthFiveADMHQColumnBlock383 depthFiveADPBQColumnExceptions383 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock383_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 383 depthFiveADPBQColumnBlock383 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock383_checked depthFiveADPBQColumnBlock383_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
