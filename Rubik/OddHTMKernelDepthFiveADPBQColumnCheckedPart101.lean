module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart101
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions404 : ADPBQColumnExceptions := [
  (16, [⟨0, 2160, 6, false, 72⟩, ⟨1, 30548, 2, true, 1388⟩, ⟨2, 17520, 9, false, 68⟩, ⟨3, 25872, 2, false, 2832⟩, ⟨5, 25968, 5, false, 68⟩, ⟨6, 31266, 6, false, 15908⟩, ⟨7, 26594, 4, true, 1388⟩, ⟨8, 4340, 13, false, 68⟩, ⟨10, 4628, 10, true, 1388⟩, ⟨11, 30260, 1, false, 68⟩, ⟨12, 17970, 12, true, 1388⟩, ⟨13, 25200, 1, false, 72⟩, ⟨15, 2832, 0, false, 2832⟩, ⟨18, 2226, 7, false, 68⟩, ⟨20, 25868, 11, true, 1388⟩, ⟨22, 25968, 5, false, 68⟩, ⟨26, 2226, 7, false, 68⟩, ⟨27, 20060, 9, false, 15908⟩, ⟨30, 20114, 8, true, 1388⟩, ⟨33, 31650, 3, true, 1388⟩, ⟨34, 2160, 6, false, 72⟩, ⟨35, 4340, 13, false, 68⟩, ⟨36, 20114, 8, true, 1388⟩, ⟨41, 25442, 15, false, 68⟩, ⟨49, 19488, 14, false, 68⟩, ⟨54, 4394, 10, false, 68⟩, ⟨64, 26210, 9, true, 1388⟩, ⟨71, 25442, 15, false, 68⟩, ⟨73, 25200, 1, false, 72⟩, ⟨87, 68, 0, false, 68⟩, ⟨103, 32261, 4, false, 995⟩, ⟨109, 28026, 14, true, 1388⟩, ⟨117, 6651, 8, false, 923⟩, ⟨119, 39936, 14, false, 754⟩, ⟨120, 36138, 3, true, 1093⟩]),
  (36, [⟨0, 2180, 13, true, 68⟩, ⟨1, 30528, 2, false, 740⟩, ⟨3, 25892, 2, false, 1388⟩, ⟨4, 20040, 8, true, 68⟩, ⟨6, 31250, 6, false, 1388⟩, ⟨7, 26610, 9, false, 17954⟩, ⟨8, 4320, 4, false, 2⟩, ⟨9, 31032, 3, true, 68⟩, ⟨10, 4608, 10, false, 740⟩, ⟨11, 30240, 12, false, 2⟩, ⟨12, 17954, 0, false, 17954⟩, ⟨13, 25220, 1, true, 68⟩, ⟨14, 19746, 14, false, 1388⟩, ⟨15, 2852, 10, false, 1388⟩, ⟨20, 25848, 2, false, 1032⟩, ⟨26, 2210, 6, false, 1032⟩, ⟨27, 20040, 8, true, 68⟩, ⟨68, 30842, 4, false, 1032⟩, ⟨98, 7630, 5, true, 1355⟩, ⟨101, 3050, 10, true, 182⟩, ⟨103, 32269, 3, true, 1259⟩, ⟨107, 13152, 4, true, 1422⟩, ⟨112, 22897, 12, true, 2359⟩, ⟨114, 7186, 5, false, 927⟩, ⟨115, 14087, 0, false, 14087⟩, ⟨117, 6658, 5, false, 999⟩, ⟨120, 36122, 8, false, 747⟩])
]

def depthFiveADPBQColumnBlock404 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock404 depthFiveADPBQColumnExceptions404

private theorem depthFiveADPBQColumnBlock404_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 404 depthFiveADMHQColumnBlock404 depthFiveADPBQColumnExceptions404 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock404_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 404 depthFiveADPBQColumnBlock404 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock404_checked depthFiveADPBQColumnBlock404_reuse

def depthFiveADPBQColumnExceptions405 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock405 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock405 depthFiveADPBQColumnExceptions405

private theorem depthFiveADPBQColumnBlock405_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 405 depthFiveADMHQColumnBlock405 depthFiveADPBQColumnExceptions405 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock405_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 405 depthFiveADPBQColumnBlock405 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock405_checked depthFiveADPBQColumnBlock405_reuse

def depthFiveADPBQColumnExceptions406 : ADPBQColumnExceptions := [
  (4, [⟨0, 4608, 10, false, 740⟩, ⟨1, 31032, 3, true, 68⟩, ⟨2, 19746, 14, false, 1388⟩, ⟨4, 17954, 0, false, 17954⟩, ⟨5, 29538, 1, false, 330⟩, ⟨6, 30240, 12, false, 2⟩, ⟨7, 25220, 1, true, 68⟩, ⟨8, 2852, 10, false, 1388⟩, ⟨9, 32402, 13, false, 330⟩, ⟨10, 1392, 3, false, 330⟩, ⟨11, 32714, 9, false, 1028⟩, ⟨12, 15428, 11, false, 1028⟩, ⟨14, 15792, 8, false, 330⟩, ⟨15, 1028, 0, false, 1028⟩, ⟨23, 32468, 7, true, 1412⟩, ⟨24, 31032, 3, true, 68⟩, ⟨31, 27452, 7, false, 1388⟩, ⟨32, 19746, 14, false, 1388⟩, ⟨42, 32714, 9, false, 1028⟩, ⟨44, 27452, 7, false, 1388⟩, ⟨47, 32706, 12, false, 17900⟩, ⟨59, 962, 6, false, 290⟩, ⟨80, 33090, 12, true, 1412⟩]),
  (8, [⟨0, 4578, 12, false, 1338⟩, ⟨2, 19680, 12, false, 786⟩, ⟨3, 25992, 8, false, 2762⟩, ⟨4, 17900, 0, false, 17900⟩, ⟨7, 25274, 2, false, 1338⟩, ⟨8, 2762, 0, false, 2762⟩, ⟨9, 32492, 13, false, 1052⟩, ⟨10, 1388, 0, false, 1388⟩, ⟨11, 32660, 1, false, 1388⟩, ⟨12, 15432, 12, true, 68⟩, ⟨13, 30120, 1, false, 1032⟩, ⟨14, 15788, 11, false, 1052⟩, ⟨19, 31028, 8, false, 17900⟩, ⟨20, 27650, 9, true, 1412⟩, ⟨21, 19680, 12, false, 786⟩, ⟨26, 306, 11, false, 290⟩, ⟨29, 29568, 14, true, 68⟩, ⟨31, 27362, 6, false, 330⟩, ⟨36, 16514, 8, true, 1412⟩, ⟨38, 34578, 13, false, 290⟩, ⟨44, 27362, 6, false, 330⟩, ⟨48, 25274, 2, false, 1338⟩, ⟨51, 25274, 2, false, 1338⟩, ⟨62, 27650, 9, true, 1412⟩, ⟨86, 31580, 1, true, 1412⟩, ⟨88, 19512, 3, false, 290⟩, ⟨92, 31580, 1, true, 1412⟩, ⟨97, 31580, 1, true, 1412⟩, ⟨104, 25488, 5, false, 290⟩]),
  (28, [⟨1, 31008, 4, false, 786⟩, ⟨2, 19700, 3, false, 17900⟩, ⟨3, 26012, 11, false, 17900⟩, ⟨4, 17880, 3, false, 2762⟩, ⟨5, 29588, 13, false, 1388⟩, ⟨6, 30290, 4, false, 1338⟩, ⟨7, 25290, 11, false, 2762⟩, ⟨8, 2778, 10, false, 1338⟩, ⟨9, 32472, 13, false, 1032⟩, ⟨10, 1368, 4, true, 68⟩, ⟨11, 32640, 6, true, 68⟩, ⟨12, 15452, 11, false, 1388⟩, ⟨13, 30140, 1, false, 1052⟩, ⟨15, 1052, 0, false, 1052⟩, ⟨19, 31008, 4, false, 786⟩, ⟨20, 27666, 5, true, 1412⟩, ⟨21, 19700, 3, false, 17900⟩, ⟨24, 31008, 4, false, 786⟩, ⟨28, 34562, 1, false, 290⟩, ⟨29, 29588, 13, false, 1388⟩, ⟨36, 16530, 3, true, 1412⟩, ⟨38, 34562, 1, false, 290⟩, ⟨42, 32640, 6, true, 68⟩, ⟨52, 16130, 6, false, 1028⟩, ⟨73, 30140, 1, false, 1052⟩, ⟨87, 2448, 9, false, 290⟩, ⟨92, 31560, 8, false, 290⟩, ⟨104, 25508, 11, true, 1412⟩, ⟨105, 25508, 11, true, 1412⟩, ⟨109, 25508, 11, true, 1412⟩])
]

def depthFiveADPBQColumnBlock406 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock406 depthFiveADPBQColumnExceptions406

private theorem depthFiveADPBQColumnBlock406_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 406 depthFiveADMHQColumnBlock406 depthFiveADPBQColumnExceptions406 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock406_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 406 depthFiveADPBQColumnBlock406 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock406_checked depthFiveADPBQColumnBlock406_reuse

def depthFiveADPBQColumnExceptions407 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock407 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock407 depthFiveADPBQColumnExceptions407

private theorem depthFiveADPBQColumnBlock407_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 407 depthFiveADMHQColumnBlock407 depthFiveADPBQColumnExceptions407 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock407_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 407 depthFiveADPBQColumnBlock407 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock407_checked depthFiveADPBQColumnBlock407_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
