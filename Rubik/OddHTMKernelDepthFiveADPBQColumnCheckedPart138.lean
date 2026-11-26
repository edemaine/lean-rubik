module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart138
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions552 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock552 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock552 depthFiveADPBQColumnExceptions552

private theorem depthFiveADPBQColumnBlock552_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 552 depthFiveADMHQColumnBlock552 depthFiveADPBQColumnExceptions552 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock552_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 552 depthFiveADPBQColumnBlock552 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock552_checked depthFiveADPBQColumnBlock552_reuse

def depthFiveADPBQColumnExceptions553 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock553 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock553 depthFiveADPBQColumnExceptions553

private theorem depthFiveADPBQColumnBlock553_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 553 depthFiveADMHQColumnBlock553 depthFiveADPBQColumnExceptions553 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock553_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 553 depthFiveADPBQColumnBlock553 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock553_checked depthFiveADPBQColumnBlock553_reuse

def depthFiveADPBQColumnExceptions554 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock554 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock554 depthFiveADPBQColumnExceptions554

private theorem depthFiveADPBQColumnBlock554_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 554 depthFiveADMHQColumnBlock554 depthFiveADPBQColumnExceptions554 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock554_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 554 depthFiveADPBQColumnBlock554 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock554_checked depthFiveADPBQColumnBlock554_reuse

def depthFiveADPBQColumnExceptions555 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock555 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock555 depthFiveADPBQColumnExceptions555

private theorem depthFiveADPBQColumnBlock555_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 555 depthFiveADMHQColumnBlock555 depthFiveADPBQColumnExceptions555 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock555_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 555 depthFiveADPBQColumnBlock555 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock555_checked depthFiveADPBQColumnBlock555_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
