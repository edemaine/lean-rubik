module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart74
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions296 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock296 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock296 depthFiveADPBQColumnExceptions296

private theorem depthFiveADPBQColumnBlock296_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 296 depthFiveADMHQColumnBlock296 depthFiveADPBQColumnExceptions296 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock296_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 296 depthFiveADPBQColumnBlock296 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock296_checked depthFiveADPBQColumnBlock296_reuse

def depthFiveADPBQColumnExceptions297 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock297 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock297 depthFiveADPBQColumnExceptions297

private theorem depthFiveADPBQColumnBlock297_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 297 depthFiveADMHQColumnBlock297 depthFiveADPBQColumnExceptions297 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock297_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 297 depthFiveADPBQColumnBlock297 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock297_checked depthFiveADPBQColumnBlock297_reuse

def depthFiveADPBQColumnExceptions298 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock298 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock298 depthFiveADPBQColumnExceptions298

private theorem depthFiveADPBQColumnBlock298_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 298 depthFiveADMHQColumnBlock298 depthFiveADPBQColumnExceptions298 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock298_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 298 depthFiveADPBQColumnBlock298 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock298_checked depthFiveADPBQColumnBlock298_reuse

def depthFiveADPBQColumnExceptions299 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock299 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock299 depthFiveADPBQColumnExceptions299

private theorem depthFiveADPBQColumnBlock299_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 299 depthFiveADMHQColumnBlock299 depthFiveADPBQColumnExceptions299 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock299_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 299 depthFiveADPBQColumnBlock299 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock299_checked depthFiveADPBQColumnBlock299_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
