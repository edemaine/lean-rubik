module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart57
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions228 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock228 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock228 depthFiveADPBQColumnExceptions228

private theorem depthFiveADPBQColumnBlock228_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 228 depthFiveADMHQColumnBlock228 depthFiveADPBQColumnExceptions228 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock228_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 228 depthFiveADPBQColumnBlock228 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock228_checked depthFiveADPBQColumnBlock228_reuse

def depthFiveADPBQColumnExceptions229 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock229 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock229 depthFiveADPBQColumnExceptions229

private theorem depthFiveADPBQColumnBlock229_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 229 depthFiveADMHQColumnBlock229 depthFiveADPBQColumnExceptions229 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock229_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 229 depthFiveADPBQColumnBlock229 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock229_checked depthFiveADPBQColumnBlock229_reuse

def depthFiveADPBQColumnExceptions230 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock230 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock230 depthFiveADPBQColumnExceptions230

private theorem depthFiveADPBQColumnBlock230_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 230 depthFiveADMHQColumnBlock230 depthFiveADPBQColumnExceptions230 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock230_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 230 depthFiveADPBQColumnBlock230 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock230_checked depthFiveADPBQColumnBlock230_reuse

def depthFiveADPBQColumnExceptions231 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock231 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock231 depthFiveADPBQColumnExceptions231

private theorem depthFiveADPBQColumnBlock231_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 231 depthFiveADMHQColumnBlock231 depthFiveADPBQColumnExceptions231 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock231_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 231 depthFiveADPBQColumnBlock231 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock231_checked depthFiveADPBQColumnBlock231_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
