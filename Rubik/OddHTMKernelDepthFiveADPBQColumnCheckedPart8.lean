module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart8
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions32 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock32 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock32 depthFiveADPBQColumnExceptions32

private theorem depthFiveADPBQColumnBlock32_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 32 depthFiveADMHQColumnBlock32 depthFiveADPBQColumnExceptions32 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock32_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 32 depthFiveADPBQColumnBlock32 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock32_checked depthFiveADPBQColumnBlock32_reuse

def depthFiveADPBQColumnExceptions33 : ADPBQColumnExceptions := [
  (48, [⟨1, 4340, 13, false, 68⟩, ⟨2, 26594, 4, true, 1388⟩, ⟨3, 2160, 6, false, 72⟩, ⟨4, 31266, 6, false, 15908⟩, ⟨5, 17970, 12, true, 1388⟩, ⟨7, 17520, 9, false, 68⟩, ⟨8, 30548, 2, true, 1388⟩, ⟨9, 19730, 14, false, 15908⟩, ⟨10, 30260, 1, false, 68⟩, ⟨11, 4628, 10, true, 1388⟩, ⟨12, 25968, 5, false, 68⟩, ⟨13, 2832, 0, false, 2832⟩, ⟨14, 31052, 1, false, 15908⟩, ⟨15, 25200, 1, false, 72⟩, ⟨18, 20114, 8, true, 1388⟩, ⟨23, 25442, 15, false, 68⟩, ⟨26, 20114, 8, true, 1388⟩, ⟨28, 25868, 11, true, 1388⟩, ⟨30, 2226, 7, false, 68⟩, ⟨31, 30552, 12, false, 68⟩, ⟨33, 25442, 15, false, 68⟩, ⟨36, 2226, 7, false, 68⟩, ⟨37, 31266, 6, false, 15908⟩, ⟨41, 31650, 3, true, 1388⟩, ⟨58, 4394, 10, false, 68⟩, ⟨59, 19488, 14, false, 68⟩, ⟨63, 19488, 14, false, 68⟩, ⟨77, 25200, 1, false, 72⟩, ⟨91, 16440, 8, false, 68⟩, ⟨103, 7257, 7, false, 3405⟩, ⟨106, 27674, 6, true, 1388⟩, ⟨114, 32846, 9, false, 3405⟩, ⟨117, 32519, 7, true, 1167⟩, ⟨119, 26122, 1, true, 6229⟩])
]

def depthFiveADPBQColumnBlock33 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock33 depthFiveADPBQColumnExceptions33

private theorem depthFiveADPBQColumnBlock33_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 33 depthFiveADMHQColumnBlock33 depthFiveADPBQColumnExceptions33 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock33_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 33 depthFiveADPBQColumnBlock33 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock33_checked depthFiveADPBQColumnBlock33_reuse

def depthFiveADPBQColumnExceptions34 : ADPBQColumnExceptions := [
  (4, [⟨0, 25892, 2, false, 1388⟩, ⟨1, 4320, 4, false, 2⟩, ⟨2, 26610, 9, false, 17954⟩, ⟨3, 2180, 13, true, 68⟩, ⟨4, 31250, 6, false, 1388⟩, ⟨7, 17540, 8, false, 15932⟩, ⟨9, 19746, 14, false, 1388⟩, ⟨10, 30240, 12, false, 2⟩, ⟨11, 4608, 10, false, 740⟩, ⟨13, 2852, 10, false, 1388⟩, ⟨14, 31032, 3, true, 68⟩, ⟨15, 25220, 1, true, 68⟩, ⟨20, 31220, 15, false, 1052⟩, ⟨23, 25458, 14, false, 1032⟩, ⟨25, 2180, 13, true, 68⟩, ⟨28, 25848, 2, false, 1032⟩, ⟨39, 17352, 7, false, 1032⟩, ⟨98, 32362, 3, true, 6416⟩, ⟨101, 14728, 12, false, 5849⟩, ⟨103, 7252, 7, true, 202⟩, ⟨107, 4677, 10, true, 905⟩, ⟨112, 15904, 8, false, 11564⟩, ⟨115, 607, 11, false, 79⟩, ⟨117, 32508, 7, true, 918⟩, ⟨119, 26115, 4, false, 2747⟩]),
  (34, [⟨0, 25848, 2, false, 1032⟩, ⟨1, 4410, 12, false, 1032⟩, ⟨3, 2210, 6, false, 1032⟩, ⟨4, 31220, 15, false, 1052⟩, ⟨5, 17946, 14, true, 1412⟩, ⟨6, 20130, 12, false, 1052⟩, ⟨7, 17570, 6, false, 1052⟩, ⟨8, 30572, 2, false, 1052⟩, ⟨10, 30330, 12, false, 290⟩, ⟨11, 4652, 10, true, 1412⟩, ⟨12, 25922, 15, false, 290⟩, ⟨13, 2808, 10, false, 2762⟩, ⟨14, 30978, 1, false, 786⟩, ⟨15, 25250, 8, false, 1338⟩, ⟨18, 20040, 8, true, 68⟩, ⟨20, 31250, 6, false, 1388⟩, ⟨22, 17946, 14, true, 1412⟩, ⟨30, 2180, 13, true, 68⟩, ⟨45, 30330, 12, false, 290⟩, ⟨56, 17298, 7, false, 290⟩, ⟨64, 30908, 2, true, 1412⟩, ⟨117, 32425, 7, true, 1164⟩]),
  (50, [⟨1, 4394, 10, false, 68⟩, ⟨2, 26540, 1, true, 1388⟩, ⟨3, 2226, 7, false, 68⟩, ⟨4, 31200, 6, false, 68⟩, ⟨6, 20114, 8, true, 1388⟩, ⟨7, 17586, 5, true, 1388⟩, ⟨8, 30552, 12, false, 68⟩, ⟨9, 19770, 12, false, 1412⟩, ⟨10, 30314, 2, false, 978⟩, ⟨11, 4632, 10, false, 810⟩, ⟨12, 25938, 1, false, 810⟩, ⟨14, 30962, 15, true, 290⟩, ⟨23, 25532, 2, false, 1412⟩, ⟨30, 2160, 6, false, 72⟩, ⟨61, 19770, 12, false, 1412⟩]),
  (58, [⟨1, 4386, 7, true, 68⟩, ⟨2, 26570, 8, false, 1388⟩, ⟨3, 2234, 9, false, 1032⟩, ⟨4, 31290, 3, false, 1052⟩, ⟨5, 17900, 0, false, 17900⟩, ⟨6, 20106, 5, false, 1052⟩, ⟨7, 17594, 9, false, 1388⟩, ⟨8, 30498, 2, true, 68⟩, ⟨10, 30306, 2, false, 786⟩, ⟨11, 4578, 12, false, 1338⟩, ⟨12, 25992, 8, false, 2762⟩, ⟨13, 2762, 0, false, 2762⟩, ⟨14, 31028, 8, false, 17900⟩, ⟨15, 25274, 2, false, 1338⟩, ⟨19, 4386, 7, true, 68⟩, ⟨23, 25488, 5, false, 290⟩, ⟨29, 17900, 0, false, 17900⟩, ⟨31, 30482, 15, true, 68⟩, ⟨39, 17348, 7, false, 1028⟩, ⟨40, 4578, 12, false, 1338⟩, ⟨41, 31580, 1, true, 1412⟩, ⟨49, 2468, 0, true, 1412⟩, ⟨53, 2468, 0, true, 1412⟩, ⟨56, 17348, 7, false, 1028⟩, ⟨58, 4370, 10, true, 68⟩, ⟨73, 2762, 0, false, 2762⟩, ⟨81, 306, 11, false, 290⟩, ⟨83, 306, 11, false, 290⟩, ⟨89, 16514, 8, true, 1412⟩, ⟨90, 16514, 8, true, 1412⟩])
]

def depthFiveADPBQColumnBlock34 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock34 depthFiveADPBQColumnExceptions34

private theorem depthFiveADPBQColumnBlock34_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 34 depthFiveADMHQColumnBlock34 depthFiveADPBQColumnExceptions34 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock34_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 34 depthFiveADPBQColumnBlock34 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock34_checked depthFiveADPBQColumnBlock34_reuse

def depthFiveADPBQColumnExceptions35 : ADPBQColumnExceptions := [
  (4, [⟨0, 25812, 1, false, 2236⟩, ⟨1, 4377, 7, false, 3647⟩, ⟨2, 26580, 4, false, 12332⟩, ⟨3, 2244, 0, false, 2244⟩, ⟨4, 31281, 5, false, 9537⟩, ⟨5, 17893, 12, true, 1387⟩, ⟨6, 20097, 4, false, 9537⟩, ⟨7, 17604, 6, false, 2241⟩, ⟨8, 30489, 1, true, 2241⟩, ⟨9, 19688, 8, false, 6306⟩, ⟨10, 30297, 2, true, 1186⟩, ⟨11, 4569, 15, true, 1186⟩, ⟨12, 26000, 6, true, 1387⟩, ⟨13, 2772, 3, false, 2064⟩, ⟨14, 31021, 4, false, 6306⟩, ⟨15, 25284, 7, false, 2064⟩, ⟨20, 31284, 3, false, 3647⟩, ⟨22, 17893, 12, true, 1387⟩, ⟨23, 25496, 11, true, 1186⟩, ⟨30, 2241, 0, false, 2241⟩, ⟨34, 25812, 1, false, 2236⟩, ⟨39, 17341, 13, true, 1382⟩, ⟨42, 4569, 15, true, 1186⟩, ⟨43, 30297, 2, true, 1186⟩, ⟨45, 30297, 2, true, 1186⟩, ⟨46, 30489, 1, true, 2241⟩, ⟨77, 25284, 7, false, 2064⟩, ⟨80, 297, 0, false, 297⟩]),
  (10, [⟨1, 4370, 10, true, 68⟩, ⟨2, 26586, 5, false, 1388⟩, ⟨3, 2250, 3, false, 1032⟩, ⟨5, 17880, 3, false, 2762⟩, ⟨7, 17610, 3, false, 1388⟩, ⟨8, 30482, 15, true, 68⟩, ⟨9, 19700, 3, false, 17900⟩, ⟨10, 30290, 4, false, 1338⟩, ⟨11, 4562, 10, false, 786⟩, ⟨12, 26012, 11, false, 17900⟩, ⟨13, 2778, 10, false, 1338⟩, ⟨14, 31008, 4, false, 786⟩, ⟨15, 25290, 11, false, 2762⟩, ⟨22, 17880, 3, false, 2762⟩, ⟨24, 4370, 10, true, 68⟩, ⟨33, 25508, 11, true, 1412⟩, ⟨41, 31560, 8, false, 290⟩, ⟨47, 26180, 15, false, 1028⟩, ⟨49, 2448, 9, false, 290⟩, ⟨52, 4386, 7, true, 68⟩, ⟨53, 2448, 9, false, 290⟩, ⟨80, 290, 0, false, 290⟩, ⟨82, 27666, 5, true, 1412⟩, ⟨84, 34562, 1, false, 290⟩, ⟨91, 16530, 3, true, 1412⟩, ⟨103, 7298, 13, false, 3090⟩])
]

def depthFiveADPBQColumnBlock35 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock35 depthFiveADPBQColumnExceptions35

private theorem depthFiveADPBQColumnBlock35_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 35 depthFiveADMHQColumnBlock35 depthFiveADPBQColumnExceptions35 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock35_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 35 depthFiveADPBQColumnBlock35 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock35_checked depthFiveADPBQColumnBlock35_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
