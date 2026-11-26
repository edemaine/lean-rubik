module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart130
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions520 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock520 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock520 depthFiveADPBQColumnExceptions520

private theorem depthFiveADPBQColumnBlock520_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 520 depthFiveADMHQColumnBlock520 depthFiveADPBQColumnExceptions520 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock520_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 520 depthFiveADPBQColumnBlock520 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock520_checked depthFiveADPBQColumnBlock520_reuse

def depthFiveADPBQColumnExceptions521 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock521 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock521 depthFiveADPBQColumnExceptions521

private theorem depthFiveADPBQColumnBlock521_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 521 depthFiveADMHQColumnBlock521 depthFiveADPBQColumnExceptions521 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock521_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 521 depthFiveADPBQColumnBlock521 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock521_checked depthFiveADPBQColumnBlock521_reuse

def depthFiveADPBQColumnExceptions522 : ADPBQColumnExceptions := [
  (52, [⟨0, 16700, 1, false, 5900⟩, ⟨1, 29447, 4, false, 17615⟩, ⟨2, 1460, 0, false, 1460⟩, ⟨3, 33460, 2, false, 5900⟩, ⟨4, 1440, 4, false, 4⟩, ⟨5, 3188, 10, true, 1382⟩, ⟨7, 33465, 2, false, 7415⟩, ⟨8, 16680, 3, false, 9⟩, ⟨9, 4272, 4, true, 436⟩, ⟨10, 28470, 9, false, 297⟩, ⟨11, 19417, 3, false, 297⟩, ⟨12, 31796, 7, true, 1382⟩, ⟨13, 18285, 12, true, 6069⟩, ⟨14, 26664, 5, true, 436⟩, ⟨15, 34433, 0, true, 6069⟩, ⟨22, 3188, 10, true, 1382⟩, ⟨24, 29447, 4, false, 17615⟩, ⟨26, 28785, 1, false, 7415⟩, ⟨27, 1440, 4, false, 4⟩, ⟨33, 4181, 10, false, 297⟩, ⟨43, 28470, 9, false, 297⟩, ⟨54, 34116, 3, false, 2241⟩, ⟨59, 34530, 3, true, 1382⟩, ⟨77, 34433, 0, true, 6069⟩])
]

def depthFiveADPBQColumnBlock522 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock522 depthFiveADPBQColumnExceptions522

private theorem depthFiveADPBQColumnBlock522_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 522 depthFiveADMHQColumnBlock522 depthFiveADPBQColumnExceptions522 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock522_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 522 depthFiveADPBQColumnBlock522 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock522_checked depthFiveADPBQColumnBlock522_reuse

def depthFiveADPBQColumnExceptions523 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock523 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock523 depthFiveADPBQColumnExceptions523

private theorem depthFiveADPBQColumnBlock523_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 523 depthFiveADMHQColumnBlock523 depthFiveADPBQColumnExceptions523 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock523_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 523 depthFiveADPBQColumnBlock523 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock523_checked depthFiveADPBQColumnBlock523_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
