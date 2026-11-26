module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart123
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions492 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock492 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock492 depthFiveADPBQColumnExceptions492

private theorem depthFiveADPBQColumnBlock492_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 492 depthFiveADMHQColumnBlock492 depthFiveADPBQColumnExceptions492 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock492_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 492 depthFiveADPBQColumnBlock492 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock492_checked depthFiveADPBQColumnBlock492_reuse

def depthFiveADPBQColumnExceptions493 : ADPBQColumnExceptions := [
  (58, [⟨1, 26250, 6, false, 17930⟩, ⟨4, 2402, 6, true, 290⟩, ⟨5, 4968, 4, false, 68⟩, ⟨6, 25532, 2, false, 1412⟩, ⟨7, 30888, 2, false, 810⟩, ⟨8, 17282, 9, false, 810⟩, ⟨9, 2492, 0, true, 1388⟩, ⟨10, 26210, 9, true, 1388⟩, ⟨11, 17372, 13, true, 1388⟩, ⟨12, 30858, 2, false, 68⟩, ⟨13, 19488, 14, false, 68⟩, ⟨14, 25442, 15, false, 68⟩, ⟨16, 31610, 4, false, 1412⟩, ⟨27, 2402, 6, true, 290⟩, ⟨120, 7416, 5, false, 2647⟩])
]

def depthFiveADPBQColumnBlock493 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock493 depthFiveADPBQColumnExceptions493

private theorem depthFiveADPBQColumnBlock493_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 493 depthFiveADMHQColumnBlock493 depthFiveADPBQColumnExceptions493 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock493_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 493 depthFiveADPBQColumnBlock493 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock493_checked depthFiveADPBQColumnBlock493_reuse

def depthFiveADPBQColumnExceptions494 : ADPBQColumnExceptions := [
  (10, [⟨0, 19442, 8, false, 786⟩, ⟨1, 26234, 6, true, 1412⟩, ⟨2, 4922, 4, false, 290⟩, ⟨5, 4988, 10, false, 1052⟩, ⟨6, 25512, 2, false, 2762⟩, ⟨7, 30908, 2, true, 1412⟩, ⟨8, 17298, 7, false, 290⟩, ⟨9, 2472, 10, false, 1032⟩, ⟨10, 26226, 14, false, 1052⟩, ⟨12, 30842, 4, false, 1032⟩, ⟨13, 19508, 7, false, 1052⟩, ⟨14, 25458, 14, false, 1032⟩, ⟨31, 17946, 14, true, 1412⟩, ⟨32, 4922, 4, false, 290⟩, ⟨34, 19442, 8, false, 786⟩, ⟨35, 17298, 7, false, 290⟩, ⟨44, 17946, 14, true, 1412⟩, ⟨58, 25922, 15, false, 290⟩, ⟨75, 4652, 10, true, 1412⟩, ⟨98, 14856, 4, false, 1467⟩]),
  (18, [⟨0, 19508, 7, false, 1052⟩, ⟨1, 26226, 14, false, 1052⟩, ⟨2, 4988, 10, false, 1052⟩, ⟨3, 31634, 4, false, 1052⟩, ⟨4, 2472, 10, false, 1032⟩, ⟨5, 4922, 4, false, 290⟩, ⟨6, 25458, 14, false, 1032⟩, ⟨7, 30842, 4, false, 1032⟩, ⟨9, 2418, 1, false, 1338⟩, ⟨10, 26234, 6, true, 1412⟩, ⟨11, 17298, 7, false, 290⟩, ⟨12, 30908, 2, true, 1412⟩, ⟨13, 19442, 8, false, 786⟩, ⟨14, 25512, 2, false, 2762⟩, ⟨18, 25220, 1, true, 68⟩, ⟨22, 4922, 4, false, 290⟩, ⟨39, 25922, 15, false, 290⟩, ⟨45, 26234, 6, true, 1412⟩, ⟨55, 19442, 8, false, 786⟩, ⟨72, 4652, 10, true, 1412⟩, ⟨117, 26357, 8, false, 1917⟩]),
  (34, [⟨0, 19488, 14, false, 68⟩, ⟨1, 26210, 9, true, 1388⟩, ⟨2, 4968, 4, false, 68⟩, ⟨4, 2492, 0, true, 1388⟩, ⟨5, 4938, 1, false, 978⟩, ⟨6, 25442, 15, false, 68⟩, ⟨7, 30858, 2, false, 68⟩, ⟨8, 17372, 13, true, 1388⟩, ⟨9, 2402, 6, true, 290⟩, ⟨10, 26250, 6, false, 17930⟩, ⟨11, 17282, 9, false, 810⟩, ⟨12, 30888, 2, false, 810⟩, ⟨14, 25532, 2, false, 1412⟩, ⟨18, 25200, 1, false, 72⟩, ⟨21, 4968, 4, false, 68⟩, ⟨37, 2492, 0, true, 1388⟩, ⟨112, 35783, 15, false, 2267⟩])
]

def depthFiveADPBQColumnBlock494 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock494 depthFiveADPBQColumnExceptions494

private theorem depthFiveADPBQColumnBlock494_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 494 depthFiveADMHQColumnBlock494 depthFiveADPBQColumnExceptions494 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock494_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 494 depthFiveADPBQColumnBlock494 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock494_checked depthFiveADPBQColumnBlock494_reuse

def depthFiveADPBQColumnExceptions495 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock495 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock495 depthFiveADPBQColumnExceptions495

private theorem depthFiveADPBQColumnBlock495_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 495 depthFiveADMHQColumnBlock495 depthFiveADPBQColumnExceptions495 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock495_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 495 depthFiveADPBQColumnBlock495 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock495_checked depthFiveADPBQColumnBlock495_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
