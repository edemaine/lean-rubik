module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart58
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions232 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock232 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock232 depthFiveADPBQColumnExceptions232

private theorem depthFiveADPBQColumnBlock232_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 232 depthFiveADMHQColumnBlock232 depthFiveADPBQColumnExceptions232 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock232_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 232 depthFiveADPBQColumnBlock232 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock232_checked depthFiveADPBQColumnBlock232_reuse

def depthFiveADPBQColumnExceptions233 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock233 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock233 depthFiveADPBQColumnExceptions233

private theorem depthFiveADPBQColumnBlock233_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 233 depthFiveADMHQColumnBlock233 depthFiveADPBQColumnExceptions233 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock233_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 233 depthFiveADPBQColumnBlock233 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock233_checked depthFiveADPBQColumnBlock233_reuse

def depthFiveADPBQColumnExceptions234 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock234 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock234 depthFiveADPBQColumnExceptions234

private theorem depthFiveADPBQColumnBlock234_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 234 depthFiveADMHQColumnBlock234 depthFiveADPBQColumnExceptions234 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock234_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 234 depthFiveADPBQColumnBlock234 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock234_checked depthFiveADPBQColumnBlock234_reuse

def depthFiveADPBQColumnExceptions235 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock235 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock235 depthFiveADPBQColumnExceptions235

private theorem depthFiveADPBQColumnBlock235_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 235 depthFiveADMHQColumnBlock235 depthFiveADPBQColumnExceptions235 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock235_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 235 depthFiveADPBQColumnBlock235 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock235_checked depthFiveADPBQColumnBlock235_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
