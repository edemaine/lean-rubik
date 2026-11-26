module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart146
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions584 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock584 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock584 depthFiveADPBQColumnExceptions584

private theorem depthFiveADPBQColumnBlock584_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 584 depthFiveADMHQColumnBlock584 depthFiveADPBQColumnExceptions584 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock584_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 584 depthFiveADPBQColumnBlock584 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock584_checked depthFiveADPBQColumnBlock584_reuse

def depthFiveADPBQColumnExceptions585 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock585 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock585 depthFiveADPBQColumnExceptions585

private theorem depthFiveADPBQColumnBlock585_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 585 depthFiveADMHQColumnBlock585 depthFiveADPBQColumnExceptions585 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock585_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 585 depthFiveADPBQColumnBlock585 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock585_checked depthFiveADPBQColumnBlock585_reuse

def depthFiveADPBQColumnExceptions586 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock586 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock586 depthFiveADPBQColumnExceptions586

private theorem depthFiveADPBQColumnBlock586_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 586 depthFiveADMHQColumnBlock586 depthFiveADPBQColumnExceptions586 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock586_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 586 depthFiveADPBQColumnBlock586 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock586_checked depthFiveADPBQColumnBlock586_reuse

def depthFiveADPBQColumnExceptions587 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock587 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock587 depthFiveADPBQColumnExceptions587

private theorem depthFiveADPBQColumnBlock587_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 587 depthFiveADMHQColumnBlock587 depthFiveADPBQColumnExceptions587 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock587_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 587 depthFiveADPBQColumnBlock587 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock587_checked depthFiveADPBQColumnBlock587_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
