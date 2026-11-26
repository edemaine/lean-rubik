module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart38
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions152 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock152 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock152 depthFiveADPBQColumnExceptions152

private theorem depthFiveADPBQColumnBlock152_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 152 depthFiveADMHQColumnBlock152 depthFiveADPBQColumnExceptions152 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock152_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 152 depthFiveADPBQColumnBlock152 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock152_checked depthFiveADPBQColumnBlock152_reuse

def depthFiveADPBQColumnExceptions153 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock153 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock153 depthFiveADPBQColumnExceptions153

private theorem depthFiveADPBQColumnBlock153_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 153 depthFiveADMHQColumnBlock153 depthFiveADPBQColumnExceptions153 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock153_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 153 depthFiveADPBQColumnBlock153 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock153_checked depthFiveADPBQColumnBlock153_reuse

def depthFiveADPBQColumnExceptions154 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock154 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock154 depthFiveADPBQColumnExceptions154

private theorem depthFiveADPBQColumnBlock154_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 154 depthFiveADMHQColumnBlock154 depthFiveADPBQColumnExceptions154 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock154_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 154 depthFiveADPBQColumnBlock154 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock154_checked depthFiveADPBQColumnBlock154_reuse

def depthFiveADPBQColumnExceptions155 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock155 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock155 depthFiveADPBQColumnExceptions155

private theorem depthFiveADPBQColumnBlock155_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 155 depthFiveADMHQColumnBlock155 depthFiveADPBQColumnExceptions155 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock155_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 155 depthFiveADPBQColumnBlock155 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock155_checked depthFiveADPBQColumnBlock155_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
