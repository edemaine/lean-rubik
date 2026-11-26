module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart10
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions40 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock40 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock40 depthFiveADPBQColumnExceptions40

private theorem depthFiveADPBQColumnBlock40_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 40 depthFiveADMHQColumnBlock40 depthFiveADPBQColumnExceptions40 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock40_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 40 depthFiveADPBQColumnBlock40 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock40_checked depthFiveADPBQColumnBlock40_reuse

def depthFiveADPBQColumnExceptions41 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock41 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock41 depthFiveADPBQColumnExceptions41

private theorem depthFiveADPBQColumnBlock41_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 41 depthFiveADMHQColumnBlock41 depthFiveADPBQColumnExceptions41 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock41_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 41 depthFiveADPBQColumnBlock41 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock41_checked depthFiveADPBQColumnBlock41_reuse

def depthFiveADPBQColumnExceptions42 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock42 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock42 depthFiveADPBQColumnExceptions42

private theorem depthFiveADPBQColumnBlock42_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 42 depthFiveADMHQColumnBlock42 depthFiveADPBQColumnExceptions42 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock42_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 42 depthFiveADPBQColumnBlock42 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock42_checked depthFiveADPBQColumnBlock42_reuse

def depthFiveADPBQColumnExceptions43 : ADPBQColumnExceptions := [
  (10, [⟨0, 25274, 2, false, 1338⟩, ⟨1, 4578, 12, false, 1338⟩, ⟨2, 25992, 8, false, 2762⟩, ⟨3, 2762, 0, false, 2762⟩, ⟨4, 31028, 8, false, 17900⟩, ⟨5, 17594, 9, false, 1388⟩, ⟨7, 17900, 0, false, 17900⟩, ⟨8, 30306, 2, false, 786⟩, ⟨10, 30498, 2, true, 68⟩, ⟨11, 4386, 7, true, 68⟩, ⟨12, 26570, 8, false, 1388⟩, ⟨13, 2234, 9, false, 1032⟩, ⟨14, 31290, 3, false, 1052⟩, ⟨19, 4578, 12, false, 1338⟩, ⟨20, 31580, 1, true, 1412⟩, ⟨21, 25992, 8, false, 2762⟩, ⟨22, 17594, 9, false, 1388⟩, ⟨24, 4578, 12, false, 1338⟩, ⟨26, 19512, 3, false, 290⟩, ⟨31, 30932, 2, false, 1028⟩, ⟨36, 2468, 0, true, 1412⟩, ⟨38, 25488, 5, false, 290⟩, ⟨44, 30932, 2, false, 1028⟩, ⟨46, 30306, 2, false, 786⟩, ⟨62, 31580, 1, true, 1412⟩, ⟨79, 4370, 10, true, 68⟩, ⟨86, 306, 11, false, 290⟩, ⟨88, 27650, 9, true, 1412⟩, ⟨92, 306, 11, false, 290⟩, ⟨104, 16514, 8, true, 1412⟩]),
  (26, [⟨0, 25290, 11, false, 2762⟩, ⟨1, 4562, 10, false, 786⟩, ⟨2, 26012, 11, false, 17900⟩, ⟨3, 2778, 10, false, 1338⟩, ⟨5, 17610, 3, false, 1388⟩, ⟨6, 19700, 3, false, 17900⟩, ⟨7, 17880, 3, false, 2762⟩, ⟨8, 30290, 4, false, 1338⟩, ⟨9, 20090, 8, false, 1052⟩, ⟨10, 30482, 15, true, 68⟩, ⟨11, 4370, 10, true, 68⟩, ⟨12, 26586, 5, false, 1388⟩, ⟨13, 2250, 3, false, 1032⟩, ⟨15, 25818, 5, false, 1032⟩, ⟨18, 19532, 13, true, 1412⟩, ⟨28, 25508, 11, true, 1412⟩, ⟨30, 2448, 9, false, 290⟩, ⟨36, 2448, 9, false, 290⟩, ⟨51, 17880, 3, false, 2762⟩, ⟨78, 4386, 7, true, 68⟩, ⟨87, 34562, 1, false, 290⟩, ⟨88, 27666, 5, true, 1412⟩, ⟨97, 290, 0, false, 290⟩, ⟨104, 16530, 3, true, 1412⟩, ⟨107, 4540, 4, true, 41⟩]),
  (56, [⟨0, 25250, 8, false, 1338⟩, ⟨1, 4652, 10, true, 1412⟩, ⟨2, 25922, 15, false, 290⟩, ⟨3, 2808, 10, false, 2762⟩, ⟨4, 30978, 1, false, 786⟩, ⟨5, 17570, 6, false, 1052⟩, ⟨7, 17946, 14, true, 1412⟩, ⟨8, 30330, 12, false, 290⟩, ⟨9, 20130, 12, false, 1052⟩, ⟨10, 30572, 2, false, 1052⟩, ⟨13, 2210, 6, false, 1032⟩, ⟨14, 31220, 15, false, 1052⟩, ⟨15, 25848, 2, false, 1032⟩, ⟨17, 25250, 8, false, 1338⟩, ⟨19, 4652, 10, true, 1412⟩, ⟨32, 25922, 15, false, 290⟩, ⟨35, 30330, 12, false, 290⟩, ⟨41, 31250, 6, false, 1388⟩, ⟨42, 4410, 12, false, 1032⟩, ⟨44, 30908, 2, true, 1412⟩, ⟨70, 17298, 7, false, 290⟩])
]

def depthFiveADPBQColumnBlock43 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock43 depthFiveADPBQColumnExceptions43

private theorem depthFiveADPBQColumnBlock43_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 43 depthFiveADMHQColumnBlock43 depthFiveADPBQColumnExceptions43 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock43_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 43 depthFiveADPBQColumnBlock43 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock43_checked depthFiveADPBQColumnBlock43_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
