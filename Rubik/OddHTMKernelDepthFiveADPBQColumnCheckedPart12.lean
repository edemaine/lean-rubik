module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart12
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions48 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock48 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock48 depthFiveADPBQColumnExceptions48

private theorem depthFiveADPBQColumnBlock48_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 48 depthFiveADMHQColumnBlock48 depthFiveADPBQColumnExceptions48 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock48_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 48 depthFiveADPBQColumnBlock48 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock48_checked depthFiveADPBQColumnBlock48_reuse

def depthFiveADPBQColumnExceptions49 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock49 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock49 depthFiveADPBQColumnExceptions49

private theorem depthFiveADPBQColumnBlock49_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 49 depthFiveADMHQColumnBlock49 depthFiveADPBQColumnExceptions49 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock49_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 49 depthFiveADPBQColumnBlock49 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock49_checked depthFiveADPBQColumnBlock49_reuse

def depthFiveADPBQColumnExceptions50 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock50 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock50 depthFiveADPBQColumnExceptions50

private theorem depthFiveADPBQColumnBlock50_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 50 depthFiveADMHQColumnBlock50 depthFiveADPBQColumnExceptions50 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock50_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 50 depthFiveADPBQColumnBlock50 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock50_checked depthFiveADPBQColumnBlock50_reuse

def depthFiveADPBQColumnExceptions51 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock51 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock51 depthFiveADPBQColumnExceptions51

private theorem depthFiveADPBQColumnBlock51_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 51 depthFiveADMHQColumnBlock51 depthFiveADPBQColumnExceptions51 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock51_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 51 depthFiveADPBQColumnBlock51 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock51_checked depthFiveADPBQColumnBlock51_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
