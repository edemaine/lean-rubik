module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart48
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions192 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock192 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock192 depthFiveADPBQColumnExceptions192

private theorem depthFiveADPBQColumnBlock192_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 192 depthFiveADMHQColumnBlock192 depthFiveADPBQColumnExceptions192 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock192_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 192 depthFiveADPBQColumnBlock192 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock192_checked depthFiveADPBQColumnBlock192_reuse

def depthFiveADPBQColumnExceptions193 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock193 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock193 depthFiveADPBQColumnExceptions193

private theorem depthFiveADPBQColumnBlock193_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 193 depthFiveADMHQColumnBlock193 depthFiveADPBQColumnExceptions193 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock193_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 193 depthFiveADPBQColumnBlock193 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock193_checked depthFiveADPBQColumnBlock193_reuse

def depthFiveADPBQColumnExceptions194 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock194 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock194 depthFiveADPBQColumnExceptions194

private theorem depthFiveADPBQColumnBlock194_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 194 depthFiveADMHQColumnBlock194 depthFiveADPBQColumnExceptions194 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock194_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 194 depthFiveADPBQColumnBlock194 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock194_checked depthFiveADPBQColumnBlock194_reuse

def depthFiveADPBQColumnExceptions195 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock195 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock195 depthFiveADPBQColumnExceptions195

private theorem depthFiveADPBQColumnBlock195_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 195 depthFiveADMHQColumnBlock195 depthFiveADPBQColumnExceptions195 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock195_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 195 depthFiveADPBQColumnBlock195 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock195_checked depthFiveADPBQColumnBlock195_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
