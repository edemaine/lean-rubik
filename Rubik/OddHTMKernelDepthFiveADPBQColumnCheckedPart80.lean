module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart80
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions320 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock320 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock320 depthFiveADPBQColumnExceptions320

private theorem depthFiveADPBQColumnBlock320_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 320 depthFiveADMHQColumnBlock320 depthFiveADPBQColumnExceptions320 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock320_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 320 depthFiveADPBQColumnBlock320 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock320_checked depthFiveADPBQColumnBlock320_reuse

def depthFiveADPBQColumnExceptions321 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock321 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock321 depthFiveADPBQColumnExceptions321

private theorem depthFiveADPBQColumnBlock321_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 321 depthFiveADMHQColumnBlock321 depthFiveADPBQColumnExceptions321 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock321_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 321 depthFiveADPBQColumnBlock321 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock321_checked depthFiveADPBQColumnBlock321_reuse

def depthFiveADPBQColumnExceptions322 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock322 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock322 depthFiveADPBQColumnExceptions322

private theorem depthFiveADPBQColumnBlock322_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 322 depthFiveADMHQColumnBlock322 depthFiveADPBQColumnExceptions322 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock322_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 322 depthFiveADPBQColumnBlock322 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock322_checked depthFiveADPBQColumnBlock322_reuse

def depthFiveADPBQColumnExceptions323 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock323 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock323 depthFiveADPBQColumnExceptions323

private theorem depthFiveADPBQColumnBlock323_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 323 depthFiveADMHQColumnBlock323 depthFiveADPBQColumnExceptions323 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock323_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 323 depthFiveADPBQColumnBlock323 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock323_checked depthFiveADPBQColumnBlock323_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
