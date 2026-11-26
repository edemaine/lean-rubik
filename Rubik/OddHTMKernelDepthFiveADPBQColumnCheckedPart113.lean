module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart113
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions452 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock452 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock452 depthFiveADPBQColumnExceptions452

private theorem depthFiveADPBQColumnBlock452_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 452 depthFiveADMHQColumnBlock452 depthFiveADPBQColumnExceptions452 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock452_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 452 depthFiveADPBQColumnBlock452 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock452_checked depthFiveADPBQColumnBlock452_reuse

def depthFiveADPBQColumnExceptions453 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock453 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock453 depthFiveADPBQColumnExceptions453

private theorem depthFiveADPBQColumnBlock453_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 453 depthFiveADMHQColumnBlock453 depthFiveADPBQColumnExceptions453 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock453_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 453 depthFiveADPBQColumnBlock453 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock453_checked depthFiveADPBQColumnBlock453_reuse

def depthFiveADPBQColumnExceptions454 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock454 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock454 depthFiveADPBQColumnExceptions454

private theorem depthFiveADPBQColumnBlock454_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 454 depthFiveADMHQColumnBlock454 depthFiveADPBQColumnExceptions454 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock454_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 454 depthFiveADPBQColumnBlock454 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock454_checked depthFiveADPBQColumnBlock454_reuse

def depthFiveADPBQColumnExceptions455 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock455 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock455 depthFiveADPBQColumnExceptions455

private theorem depthFiveADPBQColumnBlock455_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 455 depthFiveADMHQColumnBlock455 depthFiveADPBQColumnExceptions455 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock455_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 455 depthFiveADPBQColumnBlock455 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock455_checked depthFiveADPBQColumnBlock455_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
