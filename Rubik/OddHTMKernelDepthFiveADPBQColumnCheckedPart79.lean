module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart79
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions316 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock316 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock316 depthFiveADPBQColumnExceptions316

private theorem depthFiveADPBQColumnBlock316_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 316 depthFiveADMHQColumnBlock316 depthFiveADPBQColumnExceptions316 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock316_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 316 depthFiveADPBQColumnBlock316 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock316_checked depthFiveADPBQColumnBlock316_reuse

def depthFiveADPBQColumnExceptions317 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock317 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock317 depthFiveADPBQColumnExceptions317

private theorem depthFiveADPBQColumnBlock317_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 317 depthFiveADMHQColumnBlock317 depthFiveADPBQColumnExceptions317 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock317_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 317 depthFiveADPBQColumnBlock317 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock317_checked depthFiveADPBQColumnBlock317_reuse

def depthFiveADPBQColumnExceptions318 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock318 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock318 depthFiveADPBQColumnExceptions318

private theorem depthFiveADPBQColumnBlock318_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 318 depthFiveADMHQColumnBlock318 depthFiveADPBQColumnExceptions318 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock318_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 318 depthFiveADPBQColumnBlock318 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock318_checked depthFiveADPBQColumnBlock318_reuse

def depthFiveADPBQColumnExceptions319 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock319 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock319 depthFiveADPBQColumnExceptions319

private theorem depthFiveADPBQColumnBlock319_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 319 depthFiveADMHQColumnBlock319 depthFiveADPBQColumnExceptions319 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock319_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 319 depthFiveADPBQColumnBlock319 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock319_checked depthFiveADPBQColumnBlock319_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
