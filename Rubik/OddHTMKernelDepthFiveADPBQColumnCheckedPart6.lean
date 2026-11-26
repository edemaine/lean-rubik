module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart6
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions24 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock24 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock24 depthFiveADPBQColumnExceptions24

private theorem depthFiveADPBQColumnBlock24_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 24 depthFiveADMHQColumnBlock24 depthFiveADPBQColumnExceptions24 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock24_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 24 depthFiveADPBQColumnBlock24 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock24_checked depthFiveADPBQColumnBlock24_reuse

def depthFiveADPBQColumnExceptions25 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock25 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock25 depthFiveADPBQColumnExceptions25

private theorem depthFiveADPBQColumnBlock25_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 25 depthFiveADMHQColumnBlock25 depthFiveADPBQColumnExceptions25 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock25_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 25 depthFiveADPBQColumnBlock25 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock25_checked depthFiveADPBQColumnBlock25_reuse

def depthFiveADPBQColumnExceptions26 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock26 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock26 depthFiveADPBQColumnExceptions26

private theorem depthFiveADPBQColumnBlock26_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 26 depthFiveADMHQColumnBlock26 depthFiveADPBQColumnExceptions26 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock26_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 26 depthFiveADPBQColumnBlock26 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock26_checked depthFiveADPBQColumnBlock26_reuse

def depthFiveADPBQColumnExceptions27 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock27 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock27 depthFiveADPBQColumnExceptions27

private theorem depthFiveADPBQColumnBlock27_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 27 depthFiveADMHQColumnBlock27 depthFiveADPBQColumnExceptions27 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock27_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 27 depthFiveADPBQColumnBlock27 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock27_checked depthFiveADPBQColumnBlock27_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
