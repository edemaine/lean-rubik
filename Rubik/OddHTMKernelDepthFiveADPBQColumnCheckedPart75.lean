module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart75
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions300 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock300 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock300 depthFiveADPBQColumnExceptions300

private theorem depthFiveADPBQColumnBlock300_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 300 depthFiveADMHQColumnBlock300 depthFiveADPBQColumnExceptions300 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock300_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 300 depthFiveADPBQColumnBlock300 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock300_checked depthFiveADPBQColumnBlock300_reuse

def depthFiveADPBQColumnExceptions301 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock301 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock301 depthFiveADPBQColumnExceptions301

private theorem depthFiveADPBQColumnBlock301_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 301 depthFiveADMHQColumnBlock301 depthFiveADPBQColumnExceptions301 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock301_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 301 depthFiveADPBQColumnBlock301 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock301_checked depthFiveADPBQColumnBlock301_reuse

def depthFiveADPBQColumnExceptions302 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock302 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock302 depthFiveADPBQColumnExceptions302

private theorem depthFiveADPBQColumnBlock302_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 302 depthFiveADMHQColumnBlock302 depthFiveADPBQColumnExceptions302 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock302_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 302 depthFiveADPBQColumnBlock302 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock302_checked depthFiveADPBQColumnBlock302_reuse

def depthFiveADPBQColumnExceptions303 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock303 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock303 depthFiveADPBQColumnExceptions303

private theorem depthFiveADPBQColumnBlock303_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 303 depthFiveADMHQColumnBlock303 depthFiveADPBQColumnExceptions303 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock303_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 303 depthFiveADPBQColumnBlock303 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock303_checked depthFiveADPBQColumnBlock303_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
