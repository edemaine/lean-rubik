module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart104
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions416 : ADPBQColumnExceptions := [
  (40, [⟨0, 4272, 4, true, 436⟩, ⟨1, 31796, 7, true, 1382⟩, ⟨2, 19417, 3, false, 297⟩, ⟨3, 26664, 5, true, 436⟩, ⟨4, 18285, 12, true, 6069⟩, ⟨5, 29447, 4, false, 17615⟩, ⟨6, 34433, 0, true, 6069⟩, ⟨7, 28470, 9, false, 297⟩, ⟨8, 3188, 10, true, 1382⟩, ⟨9, 33460, 2, false, 5900⟩, ⟨10, 1460, 0, false, 1460⟩, ⟨11, 33465, 2, false, 7415⟩, ⟨12, 16680, 3, false, 9⟩, ⟨13, 29436, 4, false, 28036⟩, ⟨14, 16700, 1, false, 5900⟩, ⟨15, 1440, 4, false, 4⟩, ⟨19, 31796, 7, true, 1382⟩, ⟨31, 28370, 9, true, 1387⟩, ⟨33, 31920, 6, false, 1460⟩, ⟨42, 33465, 2, false, 7415⟩, ⟨50, 32394, 3, true, 1387⟩, ⟨51, 28470, 9, false, 297⟩, ⟨55, 29436, 4, false, 28036⟩, ⟨61, 33460, 2, false, 5900⟩, ⟨79, 18460, 4, true, 2241⟩, ⟨100, 1796, 10, true, 1387⟩])
]

def depthFiveADPBQColumnBlock416 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock416 depthFiveADPBQColumnExceptions416

private theorem depthFiveADPBQColumnBlock416_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 416 depthFiveADMHQColumnBlock416 depthFiveADPBQColumnExceptions416 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock416_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 416 depthFiveADPBQColumnBlock416 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock416_checked depthFiveADPBQColumnBlock416_reuse

def depthFiveADPBQColumnExceptions417 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock417 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock417 depthFiveADPBQColumnExceptions417

private theorem depthFiveADPBQColumnBlock417_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 417 depthFiveADMHQColumnBlock417 depthFiveADPBQColumnExceptions417 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock417_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 417 depthFiveADPBQColumnBlock417 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock417_checked depthFiveADPBQColumnBlock417_reuse

def depthFiveADPBQColumnExceptions418 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock418 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock418 depthFiveADPBQColumnExceptions418

private theorem depthFiveADPBQColumnBlock418_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 418 depthFiveADMHQColumnBlock418 depthFiveADPBQColumnExceptions418 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock418_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 418 depthFiveADPBQColumnBlock418 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock418_checked depthFiveADPBQColumnBlock418_reuse

def depthFiveADPBQColumnExceptions419 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock419 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock419 depthFiveADPBQColumnExceptions419

private theorem depthFiveADPBQColumnBlock419_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 419 depthFiveADMHQColumnBlock419 depthFiveADPBQColumnExceptions419 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock419_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 419 depthFiveADPBQColumnBlock419 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock419_checked depthFiveADPBQColumnBlock419_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
