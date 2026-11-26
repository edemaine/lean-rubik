module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart135
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions540 : ADPBQColumnExceptions := [
  (39, [⟨0, 16544, 8, false, 5805⟩, ⟨1, 27467, 7, true, 3095⟩, ⟨2, 704, 11, false, 214⟩, ⟨3, 34599, 7, true, 885⟩, ⟨4, 277, 11, false, 173⟩, ⟨5, 627, 11, false, 451⟩, ⟨8, 16117, 3, false, 1869⟩, ⟨9, 355, 12, true, 163⟩, ⟨10, 27399, 7, true, 1893⟩, ⟨11, 16195, 3, false, 3045⟩, ⟨12, 35264, 1, false, 6053⟩, ⟨14, 27637, 1, false, 6454⟩]),
  (48, [⟨1, 27452, 7, false, 1388⟩, ⟨2, 620, 11, true, 68⟩, ⟨3, 34608, 4, false, 740⟩, ⟨4, 240, 2, false, 2⟩, ⟨5, 650, 11, false, 330⟩, ⟨6, 27690, 8, false, 17954⟩, ⟨7, 35210, 4, false, 1388⟩, ⟨8, 16080, 9, true, 68⟩, ⟨9, 330, 0, false, 330⟩, ⟨10, 27408, 9, false, 330⟩, ⟨11, 16170, 3, false, 1028⟩, ⟨12, 35180, 1, false, 1028⟩, ⟨13, 16490, 8, false, 1028⟩, ⟨14, 27600, 5, false, 330⟩, ⟨23, 4652, 10, true, 1412⟩, ⟨24, 27452, 7, false, 1388⟩, ⟨31, 19746, 14, false, 1388⟩, ⟨33, 4652, 10, true, 1412⟩, ⟨49, 25922, 15, false, 290⟩, ⟨60, 35180, 1, false, 1028⟩, ⟨91, 30908, 2, true, 1412⟩])
]

def depthFiveADPBQColumnBlock540 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock540 depthFiveADPBQColumnExceptions540

private theorem depthFiveADPBQColumnBlock540_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 540 depthFiveADMHQColumnBlock540 depthFiveADPBQColumnExceptions540 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock540_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 540 depthFiveADPBQColumnBlock540 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock540_checked depthFiveADPBQColumnBlock540_reuse

def depthFiveADPBQColumnExceptions541 : ADPBQColumnExceptions := [
  (28, [⟨1, 27408, 9, false, 330⟩, ⟨2, 650, 11, false, 330⟩, ⟨4, 330, 0, false, 330⟩, ⟨5, 620, 11, true, 68⟩, ⟨6, 27600, 5, false, 330⟩, ⟨7, 35180, 1, false, 1028⟩, ⟨8, 16170, 3, false, 1028⟩, ⟨9, 240, 2, false, 2⟩, ⟨10, 27452, 7, false, 1388⟩, ⟨11, 16080, 9, true, 68⟩, ⟨12, 35210, 4, false, 1388⟩, ⟨14, 27690, 8, false, 17954⟩, ⟨15, 34608, 4, false, 740⟩, ⟨18, 25922, 15, false, 290⟩, ⟨20, 4652, 10, true, 1412⟩, ⟨26, 25922, 15, false, 290⟩, ⟨28, 17946, 14, true, 1412⟩, ⟨45, 27452, 7, false, 1388⟩, ⟨47, 19746, 14, false, 1388⟩, ⟨51, 35180, 1, false, 1028⟩, ⟨103, 39714, 14, true, 358⟩])
]

def depthFiveADPBQColumnBlock541 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock541 depthFiveADPBQColumnExceptions541

private theorem depthFiveADPBQColumnBlock541_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 541 depthFiveADMHQColumnBlock541 depthFiveADPBQColumnExceptions541 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock541_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 541 depthFiveADPBQColumnBlock541 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock541_checked depthFiveADPBQColumnBlock541_reuse

def depthFiveADPBQColumnExceptions542 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock542 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock542 depthFiveADPBQColumnExceptions542

private theorem depthFiveADPBQColumnBlock542_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 542 depthFiveADMHQColumnBlock542 depthFiveADPBQColumnExceptions542 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock542_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 542 depthFiveADPBQColumnBlock542 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock542_checked depthFiveADPBQColumnBlock542_reuse

def depthFiveADPBQColumnExceptions543 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock543 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock543 depthFiveADPBQColumnExceptions543

private theorem depthFiveADPBQColumnBlock543_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 543 depthFiveADMHQColumnBlock543 depthFiveADPBQColumnExceptions543 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock543_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 543 depthFiveADPBQColumnBlock543 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock543_checked depthFiveADPBQColumnBlock543_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
