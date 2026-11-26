module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart76
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions304 : ADPBQColumnExceptions := [
  (32, [⟨0, 31650, 3, true, 1388⟩, ⟨1, 17372, 13, true, 1388⟩, ⟨2, 30858, 2, false, 68⟩, ⟨3, 19488, 14, false, 68⟩, ⟨4, 25442, 15, false, 68⟩, ⟨5, 30888, 2, false, 810⟩, ⟨7, 4968, 4, false, 68⟩, ⟨8, 26210, 9, true, 1388⟩, ⟨9, 25532, 2, false, 1412⟩, ⟨10, 17282, 9, false, 810⟩, ⟨11, 26250, 6, false, 17930⟩, ⟨14, 2402, 6, true, 290⟩, ⟨21, 30858, 2, false, 68⟩, ⟨30, 25200, 1, false, 72⟩, ⟨61, 25532, 2, false, 1412⟩]),
  (52, [⟨0, 31634, 4, false, 1052⟩, ⟨1, 17352, 7, false, 1032⟩, ⟨2, 30842, 4, false, 1032⟩, ⟨3, 19508, 7, false, 1052⟩, ⟨4, 25458, 14, false, 1032⟩, ⟨5, 30908, 2, true, 1412⟩, ⟨8, 26226, 14, false, 1052⟩, ⟨9, 25512, 2, false, 2762⟩, ⟨10, 17298, 7, false, 290⟩, ⟨11, 26234, 6, true, 1412⟩, ⟨12, 4922, 4, false, 290⟩, ⟨14, 2418, 1, false, 1338⟩, ⟨15, 19442, 8, false, 786⟩, ⟨29, 30908, 2, true, 1412⟩, ⟨30, 25220, 1, true, 68⟩, ⟨39, 30330, 12, false, 290⟩, ⟨40, 26234, 6, true, 1412⟩, ⟨42, 26234, 6, true, 1412⟩, ⟨47, 4652, 10, true, 1412⟩, ⟨79, 25922, 15, false, 290⟩, ⟨107, 6752, 9, true, 903⟩])
]

def depthFiveADPBQColumnBlock304 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock304 depthFiveADPBQColumnExceptions304

private theorem depthFiveADPBQColumnBlock304_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 304 depthFiveADMHQColumnBlock304 depthFiveADPBQColumnExceptions304 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock304_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 304 depthFiveADPBQColumnBlock304 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock304_checked depthFiveADPBQColumnBlock304_reuse

def depthFiveADPBQColumnExceptions305 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock305 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock305 depthFiveADPBQColumnExceptions305

private theorem depthFiveADPBQColumnBlock305_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 305 depthFiveADMHQColumnBlock305 depthFiveADPBQColumnExceptions305 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock305_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 305 depthFiveADPBQColumnBlock305 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock305_checked depthFiveADPBQColumnBlock305_reuse

def depthFiveADPBQColumnExceptions306 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock306 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock306 depthFiveADPBQColumnExceptions306

private theorem depthFiveADPBQColumnBlock306_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 306 depthFiveADMHQColumnBlock306 depthFiveADPBQColumnExceptions306 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock306_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 306 depthFiveADPBQColumnBlock306 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock306_checked depthFiveADPBQColumnBlock306_reuse

def depthFiveADPBQColumnExceptions307 : ADPBQColumnExceptions := [
  (32, [⟨0, 31028, 8, false, 17900⟩, ⟨1, 17900, 0, false, 17900⟩, ⟨2, 30306, 2, false, 786⟩, ⟨3, 19680, 12, false, 786⟩, ⟨4, 25274, 2, false, 1338⟩, ⟨5, 30498, 2, true, 68⟩, ⟨6, 2762, 0, false, 2762⟩, ⟨7, 4578, 12, false, 1338⟩, ⟨8, 25992, 8, false, 2762⟩, ⟨9, 25802, 8, false, 1032⟩, ⟨10, 17594, 9, false, 1388⟩, ⟨11, 26570, 8, false, 1388⟩, ⟨12, 4386, 7, true, 68⟩, ⟨13, 31290, 3, false, 1052⟩, ⟨14, 2234, 9, false, 1032⟩, ⟨20, 19512, 3, false, 290⟩, ⟨26, 31580, 1, true, 1412⟩, ⟨31, 4992, 10, false, 330⟩, ⟨36, 25488, 5, false, 290⟩, ⟨38, 2468, 0, true, 1412⟩, ⟨39, 30482, 15, true, 68⟩, ⟨46, 25992, 8, false, 2762⟩, ⟨87, 16514, 8, true, 1412⟩, ⟨88, 306, 11, false, 290⟩, ⟨97, 27650, 9, true, 1412⟩, ⟨104, 34578, 13, false, 290⟩, ⟨109, 34578, 13, false, 290⟩]),
  (52, [⟨0, 31008, 4, false, 786⟩, ⟨1, 17880, 3, false, 2762⟩, ⟨2, 30290, 4, false, 1338⟩, ⟨4, 25290, 11, false, 2762⟩, ⟨5, 30482, 15, true, 68⟩, ⟨6, 2778, 10, false, 1338⟩, ⟨7, 4562, 10, false, 786⟩, ⟨8, 26012, 11, false, 17900⟩, ⟨9, 25818, 5, false, 1032⟩, ⟨10, 17610, 3, false, 1388⟩, ⟨11, 26586, 5, false, 1388⟩, ⟨12, 4370, 10, true, 68⟩, ⟨13, 31274, 9, false, 1052⟩, ⟨15, 20090, 8, false, 1052⟩, ⟨20, 19532, 13, true, 1412⟩, ⟨22, 30482, 15, true, 68⟩, ⟨28, 2448, 9, false, 290⟩, ⟨32, 30290, 4, false, 1338⟩, ⟨36, 25508, 11, true, 1412⟩, ⟨38, 2448, 9, false, 290⟩, ⟨39, 30498, 2, true, 68⟩, ⟨48, 4562, 10, false, 786⟩, ⟨51, 4562, 10, false, 786⟩, ⟨52, 30912, 2, false, 330⟩, ⟨56, 30498, 2, true, 68⟩, ⟨87, 16530, 3, true, 1412⟩, ⟨92, 27666, 5, true, 1412⟩, ⟨104, 34562, 1, false, 290⟩, ⟨109, 34562, 1, false, 290⟩])
]

def depthFiveADPBQColumnBlock307 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock307 depthFiveADPBQColumnExceptions307

private theorem depthFiveADPBQColumnBlock307_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 307 depthFiveADMHQColumnBlock307 depthFiveADPBQColumnExceptions307 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock307_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 307 depthFiveADPBQColumnBlock307 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock307_checked depthFiveADPBQColumnBlock307_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
