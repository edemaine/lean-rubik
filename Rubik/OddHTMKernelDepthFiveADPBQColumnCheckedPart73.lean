module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart73
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions292 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock292 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock292 depthFiveADPBQColumnExceptions292

private theorem depthFiveADPBQColumnBlock292_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 292 depthFiveADMHQColumnBlock292 depthFiveADPBQColumnExceptions292 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock292_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 292 depthFiveADPBQColumnBlock292 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock292_checked depthFiveADPBQColumnBlock292_reuse

def depthFiveADPBQColumnExceptions293 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock293 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock293 depthFiveADPBQColumnExceptions293

private theorem depthFiveADPBQColumnBlock293_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 293 depthFiveADMHQColumnBlock293 depthFiveADPBQColumnExceptions293 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock293_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 293 depthFiveADPBQColumnBlock293 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock293_checked depthFiveADPBQColumnBlock293_reuse

def depthFiveADPBQColumnExceptions294 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock294 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock294 depthFiveADPBQColumnExceptions294

private theorem depthFiveADPBQColumnBlock294_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 294 depthFiveADMHQColumnBlock294 depthFiveADPBQColumnExceptions294 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock294_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 294 depthFiveADPBQColumnBlock294 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock294_checked depthFiveADPBQColumnBlock294_reuse

def depthFiveADPBQColumnExceptions295 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock295 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock295 depthFiveADPBQColumnExceptions295

private theorem depthFiveADPBQColumnBlock295_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 295 depthFiveADMHQColumnBlock295 depthFiveADPBQColumnExceptions295 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock295_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 295 depthFiveADPBQColumnBlock295 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock295_checked depthFiveADPBQColumnBlock295_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
