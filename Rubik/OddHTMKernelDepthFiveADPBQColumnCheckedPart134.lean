module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart134
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions536 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock536 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock536 depthFiveADPBQColumnExceptions536

private theorem depthFiveADPBQColumnBlock536_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 536 depthFiveADMHQColumnBlock536 depthFiveADPBQColumnExceptions536 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock536_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 536 depthFiveADPBQColumnBlock536 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock536_checked depthFiveADPBQColumnBlock536_reuse

def depthFiveADPBQColumnExceptions537 : ADPBQColumnExceptions := [
  (54, [⟨0, 18265, 2, true, 5384⟩, ⟨1, 28481, 0, true, 6357⟩, ⟨2, 3175, 10, true, 1190⟩, ⟨3, 34422, 8, true, 5384⟩, ⟨4, 4288, 0, true, 1840⟩, ⟨5, 1447, 0, false, 1447⟩, ⟨6, 26680, 7, true, 1840⟩, ⟨7, 31783, 7, true, 1190⟩, ⟨8, 19437, 13, true, 6357⟩, ⟨9, 1456, 0, false, 1456⟩, ⟨10, 29433, 4, false, 7401⟩, ⟨12, 33479, 2, false, 8807⟩, ⟨13, 16687, 3, false, 5169⟩, ⟨15, 33468, 6, false, 5169⟩, ⟨16, 34422, 8, true, 5384⟩, ⟨17, 18265, 2, true, 5384⟩, ⟨18, 26915, 10, true, 6357⟩, ⟨19, 28481, 0, true, 6357⟩, ⟨21, 3175, 10, true, 1190⟩, ⟨22, 1447, 0, false, 1447⟩, ⟨24, 28481, 0, true, 6357⟩, ⟨27, 4288, 0, true, 1840⟩, ⟨30, 34527, 7, true, 6357⟩, ⟨31, 18824, 13, true, 1195⟩, ⟨36, 34527, 7, true, 6357⟩, ⟨41, 19233, 5, false, 8807⟩, ⟨50, 3277, 0, true, 1195⟩, ⟨51, 31783, 7, true, 1190⟩, ⟨70, 32391, 4, false, 6203⟩])
]

def depthFiveADPBQColumnBlock537 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock537 depthFiveADPBQColumnExceptions537

private theorem depthFiveADPBQColumnBlock537_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 537 depthFiveADMHQColumnBlock537 depthFiveADPBQColumnExceptions537 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock537_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 537 depthFiveADPBQColumnBlock537 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock537_checked depthFiveADPBQColumnBlock537_reuse

def depthFiveADPBQColumnExceptions538 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock538 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock538 depthFiveADPBQColumnExceptions538

private theorem depthFiveADPBQColumnBlock538_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 538 depthFiveADMHQColumnBlock538 depthFiveADPBQColumnExceptions538 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock538_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 538 depthFiveADPBQColumnBlock538 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock538_checked depthFiveADPBQColumnBlock538_reuse

def depthFiveADPBQColumnExceptions539 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock539 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock539 depthFiveADPBQColumnExceptions539

private theorem depthFiveADPBQColumnBlock539_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 539 depthFiveADMHQColumnBlock539 depthFiveADPBQColumnExceptions539 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock539_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 539 depthFiveADPBQColumnBlock539 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock539_checked depthFiveADPBQColumnBlock539_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
