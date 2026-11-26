module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart13
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions52 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock52 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock52 depthFiveADPBQColumnExceptions52

private theorem depthFiveADPBQColumnBlock52_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 52 depthFiveADMHQColumnBlock52 depthFiveADPBQColumnExceptions52 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock52_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 52 depthFiveADPBQColumnBlock52 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock52_checked depthFiveADPBQColumnBlock52_reuse

def depthFiveADPBQColumnExceptions53 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock53 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock53 depthFiveADPBQColumnExceptions53

private theorem depthFiveADPBQColumnBlock53_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 53 depthFiveADMHQColumnBlock53 depthFiveADPBQColumnExceptions53 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock53_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 53 depthFiveADPBQColumnBlock53 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock53_checked depthFiveADPBQColumnBlock53_reuse

def depthFiveADPBQColumnExceptions54 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock54 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock54 depthFiveADPBQColumnExceptions54

private theorem depthFiveADPBQColumnBlock54_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 54 depthFiveADMHQColumnBlock54 depthFiveADPBQColumnExceptions54 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock54_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 54 depthFiveADPBQColumnBlock54 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock54_checked depthFiveADPBQColumnBlock54_reuse

def depthFiveADPBQColumnExceptions55 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock55 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock55 depthFiveADPBQColumnExceptions55

private theorem depthFiveADPBQColumnBlock55_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 55 depthFiveADMHQColumnBlock55 depthFiveADPBQColumnExceptions55 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock55_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 55 depthFiveADPBQColumnBlock55 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock55_checked depthFiveADPBQColumnBlock55_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
