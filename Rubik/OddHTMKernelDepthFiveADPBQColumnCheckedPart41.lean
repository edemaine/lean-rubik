module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart41
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions164 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock164 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock164 depthFiveADPBQColumnExceptions164

private theorem depthFiveADPBQColumnBlock164_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 164 depthFiveADMHQColumnBlock164 depthFiveADPBQColumnExceptions164 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock164_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 164 depthFiveADPBQColumnBlock164 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock164_checked depthFiveADPBQColumnBlock164_reuse

def depthFiveADPBQColumnExceptions165 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock165 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock165 depthFiveADPBQColumnExceptions165

private theorem depthFiveADPBQColumnBlock165_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 165 depthFiveADMHQColumnBlock165 depthFiveADPBQColumnExceptions165 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock165_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 165 depthFiveADPBQColumnBlock165 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock165_checked depthFiveADPBQColumnBlock165_reuse

def depthFiveADPBQColumnExceptions166 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock166 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock166 depthFiveADPBQColumnExceptions166

private theorem depthFiveADPBQColumnBlock166_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 166 depthFiveADMHQColumnBlock166 depthFiveADPBQColumnExceptions166 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock166_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 166 depthFiveADPBQColumnBlock166 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock166_checked depthFiveADPBQColumnBlock166_reuse

def depthFiveADPBQColumnExceptions167 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock167 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock167 depthFiveADPBQColumnExceptions167

private theorem depthFiveADPBQColumnBlock167_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 167 depthFiveADMHQColumnBlock167 depthFiveADPBQColumnExceptions167 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock167_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 167 depthFiveADPBQColumnBlock167 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock167_checked depthFiveADPBQColumnBlock167_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
