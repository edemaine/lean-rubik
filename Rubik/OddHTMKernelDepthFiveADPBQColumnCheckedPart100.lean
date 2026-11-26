module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart100
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions400 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock400 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock400 depthFiveADPBQColumnExceptions400

private theorem depthFiveADPBQColumnBlock400_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 400 depthFiveADMHQColumnBlock400 depthFiveADPBQColumnExceptions400 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock400_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 400 depthFiveADPBQColumnBlock400 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock400_checked depthFiveADPBQColumnBlock400_reuse

def depthFiveADPBQColumnExceptions401 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock401 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock401 depthFiveADPBQColumnExceptions401

private theorem depthFiveADPBQColumnBlock401_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 401 depthFiveADMHQColumnBlock401 depthFiveADPBQColumnExceptions401 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock401_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 401 depthFiveADPBQColumnBlock401 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock401_checked depthFiveADPBQColumnBlock401_reuse

def depthFiveADPBQColumnExceptions402 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock402 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock402 depthFiveADPBQColumnExceptions402

private theorem depthFiveADPBQColumnBlock402_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 402 depthFiveADMHQColumnBlock402 depthFiveADPBQColumnExceptions402 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock402_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 402 depthFiveADPBQColumnBlock402 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock402_checked depthFiveADPBQColumnBlock402_reuse

def depthFiveADPBQColumnExceptions403 : ADPBQColumnExceptions := [
  (10, [⟨0, 2234, 9, false, 1032⟩, ⟨2, 17594, 9, false, 1388⟩, ⟨4, 20106, 5, false, 1052⟩, ⟨5, 25992, 8, false, 2762⟩, ⟨6, 31290, 3, false, 1052⟩, ⟨7, 26570, 8, false, 1388⟩, ⟨8, 4386, 7, true, 68⟩, ⟨9, 31028, 8, false, 17900⟩, ⟨10, 4578, 12, false, 1338⟩, ⟨11, 30306, 2, false, 786⟩, ⟨13, 25274, 2, false, 1338⟩, ⟨15, 2762, 0, false, 2762⟩, ⟨19, 30498, 2, true, 68⟩, ⟨23, 31580, 1, true, 1412⟩, ⟨29, 25992, 8, false, 2762⟩, ⟨39, 4992, 10, false, 330⟩, ⟨40, 30306, 2, false, 786⟩, ⟨43, 4578, 12, false, 1338⟩, ⟨45, 4578, 12, false, 1338⟩, ⟨47, 30932, 2, false, 1028⟩, ⟨49, 19512, 3, false, 290⟩, ⟨53, 19512, 3, false, 290⟩, ⟨63, 2468, 0, true, 1412⟩, ⟨71, 25488, 5, false, 290⟩, ⟨77, 2762, 0, false, 2762⟩, ⟨80, 34578, 13, false, 290⟩, ⟨81, 34578, 13, false, 290⟩, ⟨82, 16514, 8, true, 1412⟩, ⟨89, 27650, 9, true, 1412⟩, ⟨91, 27650, 9, true, 1412⟩]),
  (20, [⟨0, 2244, 0, false, 2244⟩, ⟨1, 30489, 1, true, 2241⟩, ⟨2, 17604, 6, false, 2241⟩, ⟨3, 25812, 1, false, 2236⟩, ⟨4, 20097, 4, false, 9537⟩, ⟨5, 26000, 6, true, 1387⟩, ⟨6, 31281, 5, false, 9537⟩, ⟨7, 26580, 4, false, 12332⟩, ⟨8, 4377, 7, false, 3647⟩, ⟨9, 31021, 4, false, 6306⟩, ⟨10, 4569, 15, true, 1186⟩, ⟨11, 30297, 2, true, 1186⟩, ⟨12, 17893, 12, true, 1387⟩, ⟨13, 25284, 7, false, 2064⟩, ⟨14, 19688, 8, false, 6306⟩, ⟨15, 2772, 3, false, 2064⟩, ⟨19, 30489, 1, true, 2241⟩, ⟨26, 2241, 0, false, 2241⟩, ⟨27, 20097, 4, false, 9537⟩, ⟨37, 20097, 4, false, 9537⟩, ⟨39, 5000, 0, true, 1382⟩, ⟨40, 30297, 2, true, 1186⟩, ⟨41, 25496, 11, true, 1186⟩, ⟨42, 30297, 2, true, 1186⟩, ⟨60, 17893, 12, true, 1387⟩, ⟨64, 26168, 6, false, 297⟩, ⟨73, 25284, 7, false, 2064⟩, ⟨84, 297, 0, false, 297⟩]),
  (26, [⟨0, 2250, 3, false, 1032⟩, ⟨1, 30482, 15, true, 68⟩, ⟨2, 17610, 3, false, 1388⟩, ⟨5, 26012, 11, false, 17900⟩, ⟨7, 26586, 5, false, 1388⟩, ⟨8, 4370, 10, true, 68⟩, ⟨10, 4562, 10, false, 786⟩, ⟨11, 30290, 4, false, 1338⟩, ⟨12, 17880, 3, false, 2762⟩, ⟨13, 25290, 11, false, 2762⟩, ⟨14, 19700, 3, false, 17900⟩, ⟨15, 2778, 10, false, 1338⟩, ⟨19, 30482, 15, true, 68⟩, ⟨23, 31560, 8, false, 290⟩, ⟨27, 20090, 8, false, 1052⟩, ⟨31, 26570, 8, false, 1388⟩, ⟨33, 31560, 8, false, 290⟩, ⟨41, 25508, 11, true, 1412⟩, ⟨60, 17880, 3, false, 2762⟩, ⟨63, 2448, 9, false, 290⟩, ⟨80, 34562, 1, false, 290⟩, ⟨84, 290, 0, false, 290⟩, ⟨89, 27666, 5, true, 1412⟩, ⟨90, 27666, 5, true, 1412⟩]),
  (56, [⟨0, 2210, 6, false, 1032⟩, ⟨1, 30572, 2, false, 1052⟩, ⟨2, 17570, 6, false, 1052⟩, ⟨3, 25848, 2, false, 1032⟩, ⟨4, 20130, 12, false, 1052⟩, ⟨5, 25922, 15, false, 290⟩, ⟨6, 31220, 15, false, 1052⟩, ⟨8, 4410, 12, false, 1032⟩, ⟨9, 30978, 1, false, 786⟩, ⟨10, 4652, 10, true, 1412⟩, ⟨11, 30330, 12, false, 290⟩, ⟨12, 17946, 14, true, 1412⟩, ⟨13, 25250, 8, false, 1338⟩, ⟨15, 2808, 10, false, 2762⟩, ⟨17, 2210, 6, false, 1032⟩, ⟨22, 25922, 15, false, 290⟩, ⟨26, 2180, 13, true, 68⟩, ⟨36, 20040, 8, true, 68⟩, ⟨42, 30330, 12, false, 290⟩, ⟨68, 30908, 2, true, 1412⟩, ⟨78, 17298, 7, false, 290⟩, ⟨107, 13098, 5, false, 824⟩])
]

def depthFiveADPBQColumnBlock403 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock403 depthFiveADPBQColumnExceptions403

private theorem depthFiveADPBQColumnBlock403_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 403 depthFiveADMHQColumnBlock403 depthFiveADPBQColumnExceptions403 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock403_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 403 depthFiveADPBQColumnBlock403 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock403_checked depthFiveADPBQColumnBlock403_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
