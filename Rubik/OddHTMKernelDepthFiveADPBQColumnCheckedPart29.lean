module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart29
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions116 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock116 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock116 depthFiveADPBQColumnExceptions116

private theorem depthFiveADPBQColumnBlock116_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 116 depthFiveADMHQColumnBlock116 depthFiveADPBQColumnExceptions116 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock116_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 116 depthFiveADPBQColumnBlock116 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock116_checked depthFiveADPBQColumnBlock116_reuse

def depthFiveADPBQColumnExceptions117 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock117 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock117 depthFiveADPBQColumnExceptions117

private theorem depthFiveADPBQColumnBlock117_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 117 depthFiveADMHQColumnBlock117 depthFiveADPBQColumnExceptions117 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock117_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 117 depthFiveADPBQColumnBlock117 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock117_checked depthFiveADPBQColumnBlock117_reuse

def depthFiveADPBQColumnExceptions118 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock118 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock118 depthFiveADPBQColumnExceptions118

private theorem depthFiveADPBQColumnBlock118_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 118 depthFiveADMHQColumnBlock118 depthFiveADPBQColumnExceptions118 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock118_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 118 depthFiveADPBQColumnBlock118 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock118_checked depthFiveADPBQColumnBlock118_reuse

def depthFiveADPBQColumnExceptions119 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock119 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock119 depthFiveADPBQColumnExceptions119

private theorem depthFiveADPBQColumnBlock119_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 119 depthFiveADMHQColumnBlock119 depthFiveADPBQColumnExceptions119 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock119_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 119 depthFiveADPBQColumnBlock119 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock119_checked depthFiveADPBQColumnBlock119_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
