module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart71
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions284 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock284 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock284 depthFiveADPBQColumnExceptions284

private theorem depthFiveADPBQColumnBlock284_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 284 depthFiveADMHQColumnBlock284 depthFiveADPBQColumnExceptions284 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock284_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 284 depthFiveADPBQColumnBlock284 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock284_checked depthFiveADPBQColumnBlock284_reuse

def depthFiveADPBQColumnExceptions285 : ADPBQColumnExceptions := [
  (25, [⟨0, 34422, 8, true, 5384⟩, ⟨1, 19437, 13, true, 6357⟩, ⟨2, 31783, 7, true, 1190⟩, ⟨3, 18265, 2, true, 5384⟩, ⟨4, 26680, 7, true, 1840⟩, ⟨6, 4288, 0, true, 1840⟩, ⟨7, 3175, 10, true, 1190⟩, ⟨8, 28481, 0, true, 6357⟩, ⟨10, 16696, 1, false, 5896⟩, ⟨11, 29433, 4, false, 7401⟩, ⟨12, 1447, 0, false, 1447⟩, ⟨13, 33468, 6, false, 5169⟩, ⟨14, 1456, 0, false, 1456⟩, ⟨15, 16687, 3, false, 5169⟩, ⟨16, 18265, 2, true, 5384⟩, ⟨17, 34422, 8, true, 5384⟩, ⟨18, 34527, 7, true, 6357⟩, ⟨21, 31783, 7, true, 1190⟩, ⟨24, 19437, 13, true, 6357⟩, ⟨26, 34527, 7, true, 6357⟩, ⟨27, 26680, 7, true, 1840⟩, ⟨29, 33479, 2, false, 8807⟩, ⟨31, 3277, 0, true, 1195⟩, ⟨32, 31783, 7, true, 1190⟩, ⟨35, 28481, 0, true, 6357⟩, ⟨36, 26915, 10, true, 6357⟩, ⟨38, 4184, 0, true, 1190⟩, ⟨48, 3175, 10, true, 1190⟩, ⟨52, 32391, 4, false, 6203⟩, ⟨53, 31936, 4, false, 5896⟩, ⟨56, 34108, 0, true, 8788⟩]),
  (45, [⟨0, 34433, 0, true, 6069⟩, ⟨1, 19417, 3, false, 297⟩, ⟨2, 31796, 7, true, 1382⟩, ⟨3, 18285, 12, true, 6069⟩, ⟨4, 26664, 5, true, 436⟩, ⟨5, 33465, 2, false, 7415⟩, ⟨6, 4272, 4, true, 436⟩, ⟨7, 3188, 10, true, 1382⟩, ⟨8, 28470, 9, false, 297⟩, ⟨10, 16680, 3, false, 9⟩, ⟨11, 29447, 4, false, 17615⟩, ⟨12, 1460, 0, false, 1460⟩, ⟨13, 33460, 2, false, 5900⟩, ⟨14, 1440, 4, false, 4⟩, ⟨15, 16700, 1, false, 5900⟩, ⟨16, 18285, 12, true, 6069⟩, ⟨17, 34433, 0, true, 6069⟩, ⟨20, 18046, 7, false, 297⟩, ⟨21, 31796, 7, true, 1382⟩, ⟨26, 34530, 3, true, 1382⟩, ⟨28, 4181, 10, false, 297⟩, ⟨39, 34116, 3, false, 2241⟩, ⟨42, 29447, 4, false, 17615⟩, ⟨48, 3188, 10, true, 1382⟩, ⟨51, 3188, 10, true, 1382⟩, ⟨114, 310, 11, false, 296⟩])
]

def depthFiveADPBQColumnBlock285 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock285 depthFiveADPBQColumnExceptions285

private theorem depthFiveADPBQColumnBlock285_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 285 depthFiveADMHQColumnBlock285 depthFiveADPBQColumnExceptions285 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock285_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 285 depthFiveADPBQColumnBlock285 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock285_checked depthFiveADPBQColumnBlock285_reuse

def depthFiveADPBQColumnExceptions286 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock286 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock286 depthFiveADPBQColumnExceptions286

private theorem depthFiveADPBQColumnBlock286_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 286 depthFiveADMHQColumnBlock286 depthFiveADPBQColumnExceptions286 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock286_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 286 depthFiveADPBQColumnBlock286 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock286_checked depthFiveADPBQColumnBlock286_reuse

def depthFiveADPBQColumnExceptions287 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock287 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock287 depthFiveADPBQColumnExceptions287

private theorem depthFiveADPBQColumnBlock287_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 287 depthFiveADMHQColumnBlock287 depthFiveADPBQColumnExceptions287 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock287_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 287 depthFiveADPBQColumnBlock287 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock287_checked depthFiveADPBQColumnBlock287_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
