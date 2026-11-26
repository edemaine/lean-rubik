module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart15
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions60 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock60 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock60 depthFiveADPBQColumnExceptions60

private theorem depthFiveADPBQColumnBlock60_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 60 depthFiveADMHQColumnBlock60 depthFiveADPBQColumnExceptions60 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock60_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 60 depthFiveADPBQColumnBlock60 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock60_checked depthFiveADPBQColumnBlock60_reuse

def depthFiveADPBQColumnExceptions61 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock61 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock61 depthFiveADPBQColumnExceptions61

private theorem depthFiveADPBQColumnBlock61_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 61 depthFiveADMHQColumnBlock61 depthFiveADPBQColumnExceptions61 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock61_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 61 depthFiveADPBQColumnBlock61 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock61_checked depthFiveADPBQColumnBlock61_reuse

def depthFiveADPBQColumnExceptions62 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock62 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock62 depthFiveADPBQColumnExceptions62

private theorem depthFiveADPBQColumnBlock62_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 62 depthFiveADMHQColumnBlock62 depthFiveADPBQColumnExceptions62 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock62_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 62 depthFiveADPBQColumnBlock62 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock62_checked depthFiveADPBQColumnBlock62_reuse

def depthFiveADPBQColumnExceptions63 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock63 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock63 depthFiveADPBQColumnExceptions63

private theorem depthFiveADPBQColumnBlock63_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 63 depthFiveADMHQColumnBlock63 depthFiveADPBQColumnExceptions63 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock63_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 63 depthFiveADPBQColumnBlock63 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock63_checked depthFiveADPBQColumnBlock63_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
