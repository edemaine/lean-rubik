module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart81
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions324 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock324 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock324 depthFiveADPBQColumnExceptions324

private theorem depthFiveADPBQColumnBlock324_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 324 depthFiveADMHQColumnBlock324 depthFiveADPBQColumnExceptions324 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock324_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 324 depthFiveADPBQColumnBlock324 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock324_checked depthFiveADPBQColumnBlock324_reuse

def depthFiveADPBQColumnExceptions325 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock325 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock325 depthFiveADPBQColumnExceptions325

private theorem depthFiveADPBQColumnBlock325_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 325 depthFiveADMHQColumnBlock325 depthFiveADPBQColumnExceptions325 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock325_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 325 depthFiveADPBQColumnBlock325 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock325_checked depthFiveADPBQColumnBlock325_reuse

def depthFiveADPBQColumnExceptions326 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock326 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock326 depthFiveADPBQColumnExceptions326

private theorem depthFiveADPBQColumnBlock326_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 326 depthFiveADMHQColumnBlock326 depthFiveADPBQColumnExceptions326 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock326_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 326 depthFiveADPBQColumnBlock326 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock326_checked depthFiveADPBQColumnBlock326_reuse

def depthFiveADPBQColumnExceptions327 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock327 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock327 depthFiveADPBQColumnExceptions327

private theorem depthFiveADPBQColumnBlock327_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 327 depthFiveADMHQColumnBlock327 depthFiveADPBQColumnExceptions327 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock327_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 327 depthFiveADPBQColumnBlock327 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock327_checked depthFiveADPBQColumnBlock327_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
