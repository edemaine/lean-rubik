module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart49
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions196 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock196 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock196 depthFiveADPBQColumnExceptions196

private theorem depthFiveADPBQColumnBlock196_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 196 depthFiveADMHQColumnBlock196 depthFiveADPBQColumnExceptions196 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock196_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 196 depthFiveADPBQColumnBlock196 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock196_checked depthFiveADPBQColumnBlock196_reuse

def depthFiveADPBQColumnExceptions197 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock197 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock197 depthFiveADPBQColumnExceptions197

private theorem depthFiveADPBQColumnBlock197_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 197 depthFiveADMHQColumnBlock197 depthFiveADPBQColumnExceptions197 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock197_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 197 depthFiveADPBQColumnBlock197 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock197_checked depthFiveADPBQColumnBlock197_reuse

def depthFiveADPBQColumnExceptions198 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock198 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock198 depthFiveADPBQColumnExceptions198

private theorem depthFiveADPBQColumnBlock198_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 198 depthFiveADMHQColumnBlock198 depthFiveADPBQColumnExceptions198 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock198_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 198 depthFiveADPBQColumnBlock198 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock198_checked depthFiveADPBQColumnBlock198_reuse

def depthFiveADPBQColumnExceptions199 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock199 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock199 depthFiveADPBQColumnExceptions199

private theorem depthFiveADPBQColumnBlock199_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 199 depthFiveADMHQColumnBlock199 depthFiveADPBQColumnExceptions199 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock199_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 199 depthFiveADPBQColumnBlock199 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock199_checked depthFiveADPBQColumnBlock199_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
