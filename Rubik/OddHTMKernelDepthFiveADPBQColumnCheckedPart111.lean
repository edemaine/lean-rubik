module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart111
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions444 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock444 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock444 depthFiveADPBQColumnExceptions444

private theorem depthFiveADPBQColumnBlock444_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 444 depthFiveADMHQColumnBlock444 depthFiveADPBQColumnExceptions444 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock444_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 444 depthFiveADPBQColumnBlock444 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock444_checked depthFiveADPBQColumnBlock444_reuse

def depthFiveADPBQColumnExceptions445 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock445 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock445 depthFiveADPBQColumnExceptions445

private theorem depthFiveADPBQColumnBlock445_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 445 depthFiveADMHQColumnBlock445 depthFiveADPBQColumnExceptions445 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock445_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 445 depthFiveADPBQColumnBlock445 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock445_checked depthFiveADPBQColumnBlock445_reuse

def depthFiveADPBQColumnExceptions446 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock446 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock446 depthFiveADPBQColumnExceptions446

private theorem depthFiveADPBQColumnBlock446_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 446 depthFiveADMHQColumnBlock446 depthFiveADPBQColumnExceptions446 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock446_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 446 depthFiveADPBQColumnBlock446 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock446_checked depthFiveADPBQColumnBlock446_reuse

def depthFiveADPBQColumnExceptions447 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock447 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock447 depthFiveADPBQColumnExceptions447

private theorem depthFiveADPBQColumnBlock447_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 447 depthFiveADMHQColumnBlock447 depthFiveADPBQColumnExceptions447 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock447_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 447 depthFiveADPBQColumnBlock447 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock447_checked depthFiveADPBQColumnBlock447_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
