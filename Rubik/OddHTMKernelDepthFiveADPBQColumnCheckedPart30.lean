module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart30
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions120 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock120 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock120 depthFiveADPBQColumnExceptions120

private theorem depthFiveADPBQColumnBlock120_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 120 depthFiveADMHQColumnBlock120 depthFiveADPBQColumnExceptions120 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock120_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 120 depthFiveADPBQColumnBlock120 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock120_checked depthFiveADPBQColumnBlock120_reuse

def depthFiveADPBQColumnExceptions121 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock121 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock121 depthFiveADPBQColumnExceptions121

private theorem depthFiveADPBQColumnBlock121_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 121 depthFiveADMHQColumnBlock121 depthFiveADPBQColumnExceptions121 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock121_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 121 depthFiveADPBQColumnBlock121 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock121_checked depthFiveADPBQColumnBlock121_reuse

def depthFiveADPBQColumnExceptions122 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock122 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock122 depthFiveADPBQColumnExceptions122

private theorem depthFiveADPBQColumnBlock122_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 122 depthFiveADMHQColumnBlock122 depthFiveADPBQColumnExceptions122 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock122_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 122 depthFiveADPBQColumnBlock122 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock122_checked depthFiveADPBQColumnBlock122_reuse

def depthFiveADPBQColumnExceptions123 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock123 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock123 depthFiveADPBQColumnExceptions123

private theorem depthFiveADPBQColumnBlock123_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 123 depthFiveADMHQColumnBlock123 depthFiveADPBQColumnExceptions123 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock123_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 123 depthFiveADPBQColumnBlock123 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock123_checked depthFiveADPBQColumnBlock123_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
