module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart43
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions172 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock172 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock172 depthFiveADPBQColumnExceptions172

private theorem depthFiveADPBQColumnBlock172_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 172 depthFiveADMHQColumnBlock172 depthFiveADPBQColumnExceptions172 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock172_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 172 depthFiveADPBQColumnBlock172 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock172_checked depthFiveADPBQColumnBlock172_reuse

def depthFiveADPBQColumnExceptions173 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock173 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock173 depthFiveADPBQColumnExceptions173

private theorem depthFiveADPBQColumnBlock173_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 173 depthFiveADMHQColumnBlock173 depthFiveADPBQColumnExceptions173 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock173_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 173 depthFiveADPBQColumnBlock173 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock173_checked depthFiveADPBQColumnBlock173_reuse

def depthFiveADPBQColumnExceptions174 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock174 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock174 depthFiveADPBQColumnExceptions174

private theorem depthFiveADPBQColumnBlock174_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 174 depthFiveADMHQColumnBlock174 depthFiveADPBQColumnExceptions174 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock174_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 174 depthFiveADPBQColumnBlock174 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock174_checked depthFiveADPBQColumnBlock174_reuse

def depthFiveADPBQColumnExceptions175 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock175 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock175 depthFiveADPBQColumnExceptions175

private theorem depthFiveADPBQColumnBlock175_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 175 depthFiveADMHQColumnBlock175 depthFiveADPBQColumnExceptions175 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock175_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 175 depthFiveADPBQColumnBlock175 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock175_checked depthFiveADPBQColumnBlock175_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
