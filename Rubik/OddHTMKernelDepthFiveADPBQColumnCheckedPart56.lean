module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart56
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions224 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock224 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock224 depthFiveADPBQColumnExceptions224

private theorem depthFiveADPBQColumnBlock224_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 224 depthFiveADMHQColumnBlock224 depthFiveADPBQColumnExceptions224 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock224_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 224 depthFiveADPBQColumnBlock224 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock224_checked depthFiveADPBQColumnBlock224_reuse

def depthFiveADPBQColumnExceptions225 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock225 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock225 depthFiveADPBQColumnExceptions225

private theorem depthFiveADPBQColumnBlock225_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 225 depthFiveADMHQColumnBlock225 depthFiveADPBQColumnExceptions225 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock225_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 225 depthFiveADPBQColumnBlock225 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock225_checked depthFiveADPBQColumnBlock225_reuse

def depthFiveADPBQColumnExceptions226 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock226 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock226 depthFiveADPBQColumnExceptions226

private theorem depthFiveADPBQColumnBlock226_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 226 depthFiveADMHQColumnBlock226 depthFiveADPBQColumnExceptions226 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock226_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 226 depthFiveADPBQColumnBlock226 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock226_checked depthFiveADPBQColumnBlock226_reuse

def depthFiveADPBQColumnExceptions227 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock227 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock227 depthFiveADPBQColumnExceptions227

private theorem depthFiveADPBQColumnBlock227_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 227 depthFiveADMHQColumnBlock227 depthFiveADPBQColumnExceptions227 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock227_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 227 depthFiveADPBQColumnBlock227 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock227_checked depthFiveADPBQColumnBlock227_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
