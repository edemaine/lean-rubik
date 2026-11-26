module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart150
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions600 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock600 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock600 depthFiveADPBQColumnExceptions600

private theorem depthFiveADPBQColumnBlock600_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 600 depthFiveADMHQColumnBlock600 depthFiveADPBQColumnExceptions600 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock600_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 600 depthFiveADPBQColumnBlock600 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock600_checked depthFiveADPBQColumnBlock600_reuse

def depthFiveADPBQColumnExceptions601 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock601 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock601 depthFiveADPBQColumnExceptions601

private theorem depthFiveADPBQColumnBlock601_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 601 depthFiveADMHQColumnBlock601 depthFiveADPBQColumnExceptions601 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock601_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 601 depthFiveADPBQColumnBlock601 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock601_checked depthFiveADPBQColumnBlock601_reuse

def depthFiveADPBQColumnExceptions602 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock602 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock602 depthFiveADPBQColumnExceptions602

private theorem depthFiveADPBQColumnBlock602_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 602 depthFiveADMHQColumnBlock602 depthFiveADPBQColumnExceptions602 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock602_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 602 depthFiveADPBQColumnBlock602 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock602_checked depthFiveADPBQColumnBlock602_reuse

def depthFiveADPBQColumnExceptions603 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock603 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock603 depthFiveADPBQColumnExceptions603

private theorem depthFiveADPBQColumnBlock603_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 603 depthFiveADMHQColumnBlock603 depthFiveADPBQColumnExceptions603 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock603_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 603 depthFiveADPBQColumnBlock603 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock603_checked depthFiveADPBQColumnBlock603_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
