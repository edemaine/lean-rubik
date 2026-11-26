module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart42
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions168 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock168 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock168 depthFiveADPBQColumnExceptions168

private theorem depthFiveADPBQColumnBlock168_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 168 depthFiveADMHQColumnBlock168 depthFiveADPBQColumnExceptions168 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock168_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 168 depthFiveADPBQColumnBlock168 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock168_checked depthFiveADPBQColumnBlock168_reuse

def depthFiveADPBQColumnExceptions169 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock169 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock169 depthFiveADPBQColumnExceptions169

private theorem depthFiveADPBQColumnBlock169_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 169 depthFiveADMHQColumnBlock169 depthFiveADPBQColumnExceptions169 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock169_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 169 depthFiveADPBQColumnBlock169 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock169_checked depthFiveADPBQColumnBlock169_reuse

def depthFiveADPBQColumnExceptions170 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock170 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock170 depthFiveADPBQColumnExceptions170

private theorem depthFiveADPBQColumnBlock170_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 170 depthFiveADMHQColumnBlock170 depthFiveADPBQColumnExceptions170 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock170_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 170 depthFiveADPBQColumnBlock170 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock170_checked depthFiveADPBQColumnBlock170_reuse

def depthFiveADPBQColumnExceptions171 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock171 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock171 depthFiveADPBQColumnExceptions171

private theorem depthFiveADPBQColumnBlock171_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 171 depthFiveADMHQColumnBlock171 depthFiveADPBQColumnExceptions171 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock171_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 171 depthFiveADPBQColumnBlock171 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock171_checked depthFiveADPBQColumnBlock171_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
