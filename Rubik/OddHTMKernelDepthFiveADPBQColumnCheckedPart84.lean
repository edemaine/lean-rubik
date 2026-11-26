module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart84
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions336 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock336 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock336 depthFiveADPBQColumnExceptions336

private theorem depthFiveADPBQColumnBlock336_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 336 depthFiveADMHQColumnBlock336 depthFiveADPBQColumnExceptions336 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock336_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 336 depthFiveADPBQColumnBlock336 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock336_checked depthFiveADPBQColumnBlock336_reuse

def depthFiveADPBQColumnExceptions337 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock337 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock337 depthFiveADPBQColumnExceptions337

private theorem depthFiveADPBQColumnBlock337_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 337 depthFiveADMHQColumnBlock337 depthFiveADPBQColumnExceptions337 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock337_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 337 depthFiveADPBQColumnBlock337 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock337_checked depthFiveADPBQColumnBlock337_reuse

def depthFiveADPBQColumnExceptions338 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock338 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock338 depthFiveADPBQColumnExceptions338

private theorem depthFiveADPBQColumnBlock338_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 338 depthFiveADMHQColumnBlock338 depthFiveADPBQColumnExceptions338 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock338_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 338 depthFiveADPBQColumnBlock338 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock338_checked depthFiveADPBQColumnBlock338_reuse

def depthFiveADPBQColumnExceptions339 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock339 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock339 depthFiveADPBQColumnExceptions339

private theorem depthFiveADPBQColumnBlock339_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 339 depthFiveADMHQColumnBlock339 depthFiveADPBQColumnExceptions339 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock339_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 339 depthFiveADPBQColumnBlock339 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock339_checked depthFiveADPBQColumnBlock339_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
