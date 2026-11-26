module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart121
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions484 : ADPBQColumnExceptions := [
  (2, [⟨0, 19754, 2, false, 17900⟩, ⟨1, 25922, 15, false, 290⟩, ⟨2, 4652, 10, true, 1412⟩, ⟨3, 30978, 1, false, 786⟩, ⟨4, 2808, 10, false, 2762⟩, ⟨6, 25250, 8, false, 1338⟩, ⟨7, 30330, 12, false, 290⟩, ⟨8, 17946, 14, true, 1412⟩, ⟨9, 2210, 6, false, 1032⟩, ⟨10, 26520, 15, false, 1032⟩, ⟨11, 17570, 6, false, 1052⟩, ⟨12, 30572, 2, false, 1052⟩, ⟨13, 20130, 12, false, 1052⟩, ⟨14, 25848, 2, false, 1032⟩, ⟨16, 30978, 1, false, 786⟩, ⟨24, 25922, 15, false, 290⟩, ⟨32, 4652, 10, true, 1412⟩, ⟨51, 30330, 12, false, 290⟩, ⟨58, 26234, 6, true, 1412⟩, ⟨75, 4922, 4, false, 290⟩, ⟨119, 6677, 8, true, 1431⟩]),
  (32, [⟨0, 19700, 3, false, 17900⟩, ⟨1, 26012, 11, false, 17900⟩, ⟨2, 4562, 10, false, 786⟩, ⟨4, 2778, 10, false, 1338⟩, ⟨5, 4370, 10, true, 68⟩, ⟨6, 25290, 11, false, 2762⟩, ⟨7, 30290, 4, false, 1338⟩, ⟨8, 17880, 3, false, 2762⟩, ⟨10, 26586, 5, false, 1388⟩, ⟨11, 17610, 3, false, 1388⟩, ⟨12, 30482, 15, true, 68⟩, ⟨14, 25818, 5, false, 1032⟩, ⟨15, 31274, 9, false, 1052⟩, ⟨18, 25508, 11, true, 1412⟩, ⟨21, 4562, 10, false, 786⟩, ⟨26, 25508, 11, true, 1412⟩, ⟨28, 19532, 13, true, 1412⟩, ⟨29, 4370, 10, true, 68⟩, ⟨32, 4562, 10, false, 786⟩, ⟨38, 19532, 13, true, 1412⟩, ⟨40, 17610, 3, false, 1388⟩, ⟨44, 17328, 7, false, 330⟩, ⟨62, 2448, 9, false, 290⟩, ⟨78, 30498, 2, true, 68⟩, ⟨87, 27666, 5, true, 1412⟩, ⟨88, 34562, 1, false, 290⟩, ⟨92, 16530, 3, true, 1412⟩, ⟨103, 36192, 8, false, 387⟩]),
  (52, [⟨0, 19680, 12, false, 786⟩, ⟨1, 25992, 8, false, 2762⟩, ⟨2, 4578, 12, false, 1338⟩, ⟨3, 31028, 8, false, 17900⟩, ⟨4, 2762, 0, false, 2762⟩, ⟨5, 4386, 7, true, 68⟩, ⟨6, 25274, 2, false, 1338⟩, ⟨7, 30306, 2, false, 786⟩, ⟨8, 17900, 0, false, 17900⟩, ⟨10, 26570, 8, false, 1388⟩, ⟨11, 17594, 9, false, 1388⟩, ⟨12, 30498, 2, true, 68⟩, ⟨13, 20106, 5, false, 1052⟩, ⟨14, 25802, 8, false, 1032⟩, ⟨15, 31290, 3, false, 1052⟩, ⟨18, 25488, 5, false, 290⟩, ⟨19, 25992, 8, false, 2762⟩, ⟨22, 4386, 7, true, 68⟩, ⟨28, 19512, 3, false, 290⟩, ⟨30, 31580, 1, true, 1412⟩, ⟨44, 17348, 7, false, 1028⟩, ⟨86, 16514, 8, true, 1412⟩, ⟨88, 34578, 13, false, 290⟩, ⟨92, 16514, 8, true, 1412⟩, ⟨104, 306, 11, false, 290⟩, ⟨105, 306, 11, false, 290⟩]),
  (56, [⟨0, 19746, 14, false, 1388⟩, ⟨2, 4608, 10, false, 740⟩, ⟨4, 2852, 10, false, 1388⟩, ⟨5, 4320, 4, false, 2⟩, ⟨6, 25220, 1, true, 68⟩, ⟨7, 30240, 12, false, 2⟩, ⟨8, 17954, 0, false, 17954⟩, ⟨9, 2180, 13, true, 68⟩, ⟨12, 30528, 2, false, 740⟩, ⟨13, 20040, 8, true, 68⟩, ⟨14, 25892, 2, false, 1388⟩, ⟨15, 31250, 6, false, 1388⟩, ⟨16, 31032, 3, true, 68⟩, ⟨20, 2472, 10, false, 1032⟩, ⟨28, 19508, 7, false, 1052⟩, ⟨30, 31634, 4, false, 1052⟩, ⟨33, 2210, 6, false, 1032⟩, ⟨34, 19746, 14, false, 1388⟩, ⟨37, 2852, 10, false, 1388⟩, ⟨50, 4988, 10, false, 1052⟩, ⟨56, 26520, 15, false, 1032⟩, ⟨98, 14728, 12, false, 5849⟩, ⟨103, 36122, 8, false, 747⟩, ⟨107, 32851, 15, true, 9747⟩, ⟨112, 35903, 1, false, 1473⟩, ⟨114, 13152, 4, true, 1422⟩, ⟨115, 25005, 7, false, 7409⟩, ⟨117, 26115, 4, false, 2747⟩, ⟨119, 6658, 5, false, 999⟩, ⟨120, 7252, 7, true, 202⟩])
]

def depthFiveADPBQColumnBlock484 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock484 depthFiveADPBQColumnExceptions484

private theorem depthFiveADPBQColumnBlock484_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 484 depthFiveADMHQColumnBlock484 depthFiveADPBQColumnExceptions484 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock484_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 484 depthFiveADPBQColumnBlock484 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock484_checked depthFiveADPBQColumnBlock484_reuse

def depthFiveADPBQColumnExceptions485 : ADPBQColumnExceptions := [
  (12, [⟨0, 19730, 14, false, 15908⟩, ⟨1, 25968, 5, false, 68⟩, ⟨2, 4628, 10, true, 1388⟩, ⟨3, 31052, 1, false, 15908⟩, ⟨4, 2832, 0, false, 2832⟩, ⟨5, 4340, 13, false, 68⟩, ⟨7, 30260, 1, false, 68⟩, ⟨8, 17970, 12, true, 1388⟩, ⟨9, 2160, 6, false, 72⟩, ⟨10, 26594, 4, true, 1388⟩, ⟨11, 17520, 9, false, 68⟩, ⟨12, 30548, 2, true, 1388⟩, ⟨13, 20060, 9, false, 15908⟩, ⟨14, 25872, 2, false, 2832⟩, ⟨20, 2492, 0, true, 1388⟩, ⟨22, 4340, 13, false, 68⟩, ⟨26, 25442, 15, false, 68⟩, ⟨28, 19488, 14, false, 68⟩, ⟨30, 31650, 3, true, 1388⟩, ⟨36, 31650, 3, true, 1388⟩, ⟨38, 19488, 14, false, 68⟩, ⟨41, 20114, 8, true, 1388⟩, ⟨44, 17372, 13, true, 1388⟩, ⟨47, 17586, 5, true, 1388⟩, ⟨49, 25868, 11, true, 1388⟩, ⟨52, 26210, 9, true, 1388⟩, ⟨53, 25868, 11, true, 1388⟩, ⟨59, 31200, 6, false, 68⟩, ⟨63, 31200, 6, false, 68⟩, ⟨98, 14719, 15, true, 6229⟩, ⟨99, 27674, 6, true, 1388⟩, ⟨103, 36138, 3, true, 1093⟩, ⟨107, 32846, 9, false, 3405⟩, ⟨112, 35892, 2, true, 40⟩, ⟨114, 13172, 1, true, 6932⟩, ⟨117, 26122, 1, true, 6229⟩, ⟨119, 6651, 8, false, 923⟩, ⟨120, 7257, 7, false, 3405⟩])
]

def depthFiveADPBQColumnBlock485 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock485 depthFiveADPBQColumnExceptions485

private theorem depthFiveADPBQColumnBlock485_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 485 depthFiveADMHQColumnBlock485 depthFiveADPBQColumnExceptions485 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock485_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 485 depthFiveADPBQColumnBlock485 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock485_checked depthFiveADPBQColumnBlock485_reuse

def depthFiveADPBQColumnExceptions486 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock486 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock486 depthFiveADPBQColumnExceptions486

private theorem depthFiveADPBQColumnBlock486_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 486 depthFiveADMHQColumnBlock486 depthFiveADPBQColumnExceptions486 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock486_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 486 depthFiveADPBQColumnBlock486 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock486_checked depthFiveADPBQColumnBlock486_reuse

def depthFiveADPBQColumnExceptions487 : ADPBQColumnExceptions := [
  (52, [⟨0, 20130, 12, false, 1052⟩, ⟨1, 26520, 15, false, 1032⟩, ⟨4, 2210, 6, false, 1032⟩, ⟨5, 4652, 10, true, 1412⟩, ⟨6, 25848, 2, false, 1032⟩, ⟨7, 30572, 2, false, 1052⟩, ⟨8, 17570, 6, false, 1052⟩, ⟨9, 2808, 10, false, 2762⟩, ⟨10, 25922, 15, false, 290⟩, ⟨11, 17946, 14, true, 1412⟩, ⟨12, 30330, 12, false, 290⟩, ⟨13, 19754, 2, false, 17900⟩, ⟨14, 25250, 8, false, 1338⟩, ⟨15, 30978, 1, false, 786⟩, ⟨18, 25892, 2, false, 1388⟩, ⟨22, 4652, 10, true, 1412⟩, ⟨24, 26520, 15, false, 1032⟩, ⟨39, 26234, 6, true, 1412⟩, ⟨45, 25922, 15, false, 290⟩, ⟨60, 30330, 12, false, 290⟩, ⟨72, 4922, 4, false, 290⟩, ⟨114, 13244, 12, true, 8926⟩])
]

def depthFiveADPBQColumnBlock487 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock487 depthFiveADPBQColumnExceptions487

private theorem depthFiveADPBQColumnBlock487_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 487 depthFiveADMHQColumnBlock487 depthFiveADPBQColumnExceptions487 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock487_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 487 depthFiveADPBQColumnBlock487 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock487_checked depthFiveADPBQColumnBlock487_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
