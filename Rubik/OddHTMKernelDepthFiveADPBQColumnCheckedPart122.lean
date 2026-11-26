module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart122
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions488 : ADPBQColumnExceptions := [
  (18, [⟨0, 20040, 8, true, 68⟩, ⟨3, 31250, 6, false, 1388⟩, ⟨4, 2180, 13, true, 68⟩, ⟨5, 4608, 10, false, 740⟩, ⟨6, 25892, 2, false, 1388⟩, ⟨7, 30528, 2, false, 740⟩, ⟨8, 17540, 8, false, 15932⟩, ⟨10, 25988, 1, false, 15932⟩, ⟨11, 17954, 0, false, 17954⟩, ⟨13, 19746, 14, false, 1388⟩, ⟨14, 25220, 1, true, 68⟩, ⟨15, 31032, 3, true, 68⟩, ⟨20, 2210, 6, false, 1032⟩, ⟨23, 2472, 10, false, 1032⟩, ⟨28, 20130, 12, false, 1052⟩, ⟨39, 26226, 14, false, 1052⟩, ⟨52, 26520, 15, false, 1032⟩, ⟨55, 19746, 14, false, 1388⟩, ⟨69, 31032, 3, true, 68⟩, ⟨98, 14619, 8, false, 999⟩, ⟨101, 7834, 14, false, 2747⟩, ⟨103, 36326, 2, true, 9747⟩, ⟨107, 33104, 15, true, 7659⟩, ⟨114, 13256, 9, true, 1259⟩, ⟨117, 26187, 9, true, 6416⟩, ⟨119, 6594, 7, true, 182⟩, ⟨120, 7536, 14, true, 1422⟩]),
  (34, [⟨0, 20060, 9, false, 15908⟩, ⟨1, 26594, 4, true, 1388⟩, ⟨2, 4340, 13, false, 68⟩, ⟨3, 31266, 6, false, 15908⟩, ⟨5, 4628, 10, true, 1388⟩, ⟨6, 25872, 2, false, 2832⟩, ⟨7, 30548, 2, true, 1388⟩, ⟨8, 17520, 9, false, 68⟩, ⟨9, 2832, 0, false, 2832⟩, ⟨10, 25968, 5, false, 68⟩, ⟨11, 17970, 12, true, 1388⟩, ⟨12, 30260, 1, false, 68⟩, ⟨13, 19730, 14, false, 15908⟩, ⟨14, 25200, 1, false, 72⟩, ⟨15, 31052, 1, false, 15908⟩, ⟨18, 25868, 11, true, 1388⟩, ⟨20, 2226, 7, false, 68⟩, ⟨30, 31200, 6, false, 68⟩, ⟨33, 2492, 0, true, 1388⟩, ⟨34, 20060, 9, false, 15908⟩, ⟨38, 20114, 8, true, 1388⟩, ⟨41, 19488, 14, false, 68⟩, ⟨49, 25442, 15, false, 68⟩, ⟨53, 25442, 15, false, 68⟩, ⟨56, 26210, 9, true, 1388⟩, ⟨59, 31650, 3, true, 1388⟩, ⟨64, 4968, 4, false, 68⟩, ⟨86, 15912, 3, false, 68⟩, ⟨93, 27674, 6, true, 1388⟩, ⟨98, 14626, 5, false, 923⟩, ⟨101, 7827, 11, true, 6229⟩, ⟨103, 36331, 3, false, 3405⟩, ⟨107, 33118, 2, true, 6932⟩, ⟨114, 13270, 14, false, 995⟩, ⟨116, 34820, 15, true, 1388⟩, ⟨117, 26194, 14, false, 923⟩, ⟨119, 6578, 8, false, 754⟩]),
  (42, [⟨0, 20090, 8, false, 1052⟩, ⟨1, 26586, 5, false, 1388⟩, ⟨2, 4370, 10, true, 68⟩, ⟨3, 31274, 9, false, 1052⟩, ⟨6, 25818, 5, false, 1032⟩, ⟨7, 30482, 15, true, 68⟩, ⟨8, 17610, 3, false, 1388⟩, ⟨9, 2778, 10, false, 1338⟩, ⟨10, 26012, 11, false, 17900⟩, ⟨11, 17880, 3, false, 2762⟩, ⟨12, 30290, 4, false, 1338⟩, ⟨13, 19700, 3, false, 17900⟩, ⟨14, 25290, 11, false, 2762⟩, ⟨16, 31274, 9, false, 1052⟩, ⟨19, 26586, 5, false, 1388⟩, ⟨22, 4562, 10, false, 786⟩, ⟨29, 4562, 10, false, 786⟩, ⟨33, 2448, 9, false, 290⟩, ⟨39, 26180, 15, false, 1028⟩, ⟨41, 19532, 13, true, 1412⟩, ⟨43, 26012, 11, false, 17900⟩, ⟨44, 17594, 9, false, 1388⟩, ⟨47, 17328, 7, false, 330⟩, ⟨49, 25508, 11, true, 1412⟩, ⟨70, 30498, 2, true, 68⟩, ⟨71, 19532, 13, true, 1412⟩, ⟨80, 27666, 5, true, 1412⟩, ⟨82, 290, 0, false, 290⟩, ⟨84, 16530, 3, true, 1412⟩, ⟨89, 34562, 1, false, 290⟩]),
  (58, [⟨1, 26570, 8, false, 1388⟩, ⟨2, 4386, 7, true, 68⟩, ⟨5, 4578, 12, false, 1338⟩, ⟨6, 25802, 8, false, 1032⟩, ⟨7, 30498, 2, true, 68⟩, ⟨8, 17594, 9, false, 1388⟩, ⟨9, 2762, 0, false, 2762⟩, ⟨10, 25992, 8, false, 2762⟩, ⟨11, 17900, 0, false, 17900⟩, ⟨12, 30306, 2, false, 786⟩, ⟨14, 25274, 2, false, 1338⟩, ⟨15, 31028, 8, false, 17900⟩, ⟨23, 2468, 0, true, 1412⟩, ⟨24, 26570, 8, false, 1388⟩, ⟨32, 4386, 7, true, 68⟩, ⟨33, 2468, 0, true, 1412⟩, ⟨41, 19512, 3, false, 290⟩, ⟨42, 17900, 0, false, 17900⟩, ⟨43, 25992, 8, false, 2762⟩, ⟨49, 25488, 5, false, 290⟩, ⟨66, 25274, 2, false, 1338⟩, ⟨80, 27650, 9, true, 1412⟩, ⟨82, 306, 11, false, 290⟩, ⟨84, 16514, 8, true, 1412⟩, ⟨90, 34578, 13, false, 290⟩, ⟨91, 34578, 13, false, 290⟩, ⟨117, 26239, 10, true, 6079⟩])
]

def depthFiveADPBQColumnBlock488 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock488 depthFiveADPBQColumnExceptions488

private theorem depthFiveADPBQColumnBlock488_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 488 depthFiveADMHQColumnBlock488 depthFiveADPBQColumnExceptions488 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock488_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 488 depthFiveADPBQColumnBlock488 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock488_checked depthFiveADPBQColumnBlock488_reuse

def depthFiveADPBQColumnExceptions489 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock489 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock489 depthFiveADPBQColumnExceptions489

private theorem depthFiveADPBQColumnBlock489_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 489 depthFiveADMHQColumnBlock489 depthFiveADPBQColumnExceptions489 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock489_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 489 depthFiveADPBQColumnBlock489 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock489_checked depthFiveADPBQColumnBlock489_reuse

def depthFiveADPBQColumnExceptions490 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock490 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock490 depthFiveADPBQColumnExceptions490

private theorem depthFiveADPBQColumnBlock490_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 490 depthFiveADMHQColumnBlock490 depthFiveADPBQColumnExceptions490 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock490_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 490 depthFiveADPBQColumnBlock490 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock490_checked depthFiveADPBQColumnBlock490_reuse

def depthFiveADPBQColumnExceptions491 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock491 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock491 depthFiveADPBQColumnExceptions491

private theorem depthFiveADPBQColumnBlock491_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 491 depthFiveADMHQColumnBlock491 depthFiveADPBQColumnExceptions491 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock491_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 491 depthFiveADPBQColumnBlock491 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock491_checked depthFiveADPBQColumnBlock491_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
