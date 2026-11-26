module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart98
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions392 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock392 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock392 depthFiveADPBQColumnExceptions392

private theorem depthFiveADPBQColumnBlock392_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 392 depthFiveADMHQColumnBlock392 depthFiveADPBQColumnExceptions392 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock392_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 392 depthFiveADPBQColumnBlock392 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock392_checked depthFiveADPBQColumnBlock392_reuse

def depthFiveADPBQColumnExceptions393 : ADPBQColumnExceptions := [
  (48, [⟨0, 2832, 0, false, 2832⟩, ⟨1, 30260, 1, false, 68⟩, ⟨2, 17970, 12, true, 1388⟩, ⟨4, 19730, 14, false, 15908⟩, ⟨6, 31052, 1, false, 15908⟩, ⟨7, 25968, 5, false, 68⟩, ⟨8, 4628, 10, true, 1388⟩, ⟨9, 31266, 6, false, 15908⟩, ⟨10, 4340, 13, false, 68⟩, ⟨11, 30548, 2, true, 1388⟩, ⟨12, 17520, 9, false, 68⟩, ⟨13, 25872, 2, false, 2832⟩, ⟨14, 20060, 9, false, 15908⟩, ⟨15, 2160, 6, false, 72⟩, ⟨16, 25200, 1, false, 72⟩, ⟨23, 31200, 6, false, 68⟩, ⟨26, 2492, 0, true, 1388⟩, ⟨30, 19488, 14, false, 68⟩, ⟨33, 31200, 6, false, 68⟩, ⟨36, 19488, 14, false, 68⟩, ⟨38, 31650, 3, true, 1388⟩, ⟨39, 4394, 10, false, 68⟩, ⟨44, 26210, 9, true, 1388⟩, ⟨53, 20114, 8, true, 1388⟩, ⟨59, 2226, 7, false, 68⟩, ⟨63, 2226, 7, false, 68⟩, ⟨65, 31266, 6, false, 15908⟩, ⟨66, 20060, 9, false, 15908⟩, ⟨84, 68, 0, false, 68⟩, ⟨92, 34628, 7, true, 1388⟩, ⟨98, 7827, 11, true, 6229⟩, ⟨101, 3215, 10, true, 1167⟩, ⟨103, 31729, 7, true, 1093⟩, ⟨107, 13270, 14, false, 995⟩, ⟨114, 6842, 9, true, 1093⟩, ⟨117, 6578, 8, false, 754⟩])
]

def depthFiveADPBQColumnBlock393 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock393 depthFiveADPBQColumnExceptions393

private theorem depthFiveADPBQColumnBlock393_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 393 depthFiveADMHQColumnBlock393 depthFiveADPBQColumnExceptions393 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock393_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 393 depthFiveADPBQColumnBlock393 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock393_checked depthFiveADPBQColumnBlock393_reuse

def depthFiveADPBQColumnExceptions394 : ADPBQColumnExceptions := [
  (4, [⟨0, 2852, 10, false, 1388⟩, ⟨1, 30240, 12, false, 2⟩, ⟨3, 25220, 1, true, 68⟩, ⟨4, 19746, 14, false, 1388⟩, ⟨5, 26610, 9, false, 17954⟩, ⟨6, 31032, 3, true, 68⟩, ⟨8, 4608, 10, false, 740⟩, ⟨9, 31250, 6, false, 1388⟩, ⟨10, 4320, 4, false, 2⟩, ⟨11, 30528, 2, false, 740⟩, ⟨13, 25892, 2, false, 1388⟩, ⟨14, 20040, 8, true, 68⟩, ⟨15, 2180, 13, true, 68⟩, ⟨20, 25458, 14, false, 1032⟩, ⟨28, 31634, 4, false, 1052⟩, ⟨36, 19508, 7, false, 1052⟩, ⟨47, 30572, 2, false, 1052⟩, ⟨66, 20040, 8, true, 68⟩, ⟨98, 7834, 14, false, 2747⟩, ⟨101, 3204, 10, true, 918⟩, ⟨103, 31745, 7, true, 905⟩, ⟨107, 13256, 9, true, 1259⟩, ⟨117, 6594, 7, true, 182⟩, ⟨119, 39797, 8, true, 1355⟩, ⟨120, 36326, 2, true, 9747⟩]),
  (34, [⟨0, 2808, 10, false, 2762⟩, ⟨1, 30330, 12, false, 290⟩, ⟨2, 17946, 14, true, 1412⟩, ⟨3, 25250, 8, false, 1338⟩, ⟨4, 19754, 2, false, 17900⟩, ⟨6, 30978, 1, false, 786⟩, ⟨7, 25922, 15, false, 290⟩, ⟨8, 4652, 10, true, 1412⟩, ⟨9, 31220, 15, false, 1052⟩, ⟨11, 30572, 2, false, 1052⟩, ⟨12, 17570, 6, false, 1052⟩, ⟨13, 25848, 2, false, 1032⟩, ⟨15, 2210, 6, false, 1032⟩, ⟨24, 30330, 12, false, 290⟩, ⟨32, 17946, 14, true, 1412⟩, ⟨44, 26234, 6, true, 1412⟩, ⟨50, 30908, 2, true, 1412⟩, ⟨51, 25922, 15, false, 290⟩, ⟨52, 17298, 7, false, 290⟩]),
  (50, [⟨4, 19770, 12, false, 1412⟩, ⟨5, 26540, 1, true, 1388⟩, ⟨6, 30962, 15, true, 290⟩, ⟨7, 25938, 1, false, 810⟩, ⟨8, 4632, 10, false, 810⟩, ⟨9, 31200, 6, false, 68⟩, ⟨10, 4394, 10, false, 68⟩, ⟨11, 30552, 12, false, 68⟩, ⟨12, 17586, 5, true, 1388⟩, ⟨14, 20114, 8, true, 1388⟩, ⟨15, 2226, 7, false, 68⟩, ⟨16, 25266, 14, true, 290⟩, ⟨17, 2828, 10, false, 1412⟩]),
  (58, [⟨0, 2762, 0, false, 2762⟩, ⟨1, 30306, 2, false, 786⟩, ⟨2, 17900, 0, false, 17900⟩, ⟨5, 26570, 8, false, 1388⟩, ⟨6, 31028, 8, false, 17900⟩, ⟨7, 25992, 8, false, 2762⟩, ⟨8, 4578, 12, false, 1338⟩, ⟨9, 31290, 3, false, 1052⟩, ⟨10, 4386, 7, true, 68⟩, ⟨11, 30498, 2, true, 68⟩, ⟨12, 17594, 9, false, 1388⟩, ⟨15, 2234, 9, false, 1032⟩, ⟨18, 2468, 0, true, 1412⟩, ⟨19, 30306, 2, false, 786⟩, ⟨20, 25488, 5, false, 290⟩, ⟨21, 17900, 0, false, 17900⟩, ⟨22, 26570, 8, false, 1388⟩, ⟨28, 31580, 1, true, 1412⟩, ⟨30, 19512, 3, false, 290⟩, ⟨31, 26160, 15, false, 330⟩, ⟨35, 4578, 12, false, 1338⟩, ⟨36, 19512, 3, false, 290⟩, ⟨38, 31580, 1, true, 1412⟩, ⟨44, 26160, 15, false, 330⟩, ⟨46, 4578, 12, false, 1338⟩, ⟨86, 34578, 13, false, 290⟩, ⟨88, 16514, 8, true, 1412⟩, ⟨97, 34578, 13, false, 290⟩, ⟨104, 27650, 9, true, 1412⟩])
]

def depthFiveADPBQColumnBlock394 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock394 depthFiveADPBQColumnExceptions394

private theorem depthFiveADPBQColumnBlock394_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 394 depthFiveADMHQColumnBlock394 depthFiveADPBQColumnExceptions394 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock394_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 394 depthFiveADPBQColumnBlock394 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock394_checked depthFiveADPBQColumnBlock394_reuse

def depthFiveADPBQColumnExceptions395 : ADPBQColumnExceptions := [
  (4, [⟨0, 2772, 3, false, 2064⟩, ⟨1, 30297, 2, true, 1186⟩, ⟨2, 17893, 12, true, 1387⟩, ⟨3, 25284, 7, false, 2064⟩, ⟨4, 19688, 8, false, 6306⟩, ⟨5, 26580, 4, false, 12332⟩, ⟨6, 31021, 4, false, 6306⟩, ⟨7, 26000, 6, true, 1387⟩, ⟨8, 4569, 15, true, 1186⟩, ⟨9, 31281, 5, false, 9537⟩, ⟨10, 4377, 7, false, 3647⟩, ⟨11, 30489, 1, true, 2241⟩, ⟨12, 17604, 6, false, 2241⟩, ⟨13, 25812, 1, false, 2236⟩, ⟨14, 20097, 4, false, 9537⟩, ⟨15, 2244, 0, false, 2244⟩, ⟨16, 25284, 7, false, 2064⟩, ⟨17, 2772, 3, false, 2064⟩, ⟨18, 2461, 0, true, 1387⟩, ⟨19, 30297, 2, true, 1186⟩, ⟨20, 25496, 11, true, 1186⟩, ⟨21, 17893, 12, true, 1387⟩, ⟨24, 30297, 2, true, 1186⟩, ⟨25, 25284, 7, false, 2064⟩, ⟨26, 2461, 0, true, 1387⟩, ⟨30, 19520, 13, true, 1387⟩, ⟨40, 30489, 1, true, 2241⟩, ⟨44, 26168, 6, false, 297⟩, ⟨55, 25812, 1, false, 2236⟩, ⟨87, 297, 0, false, 297⟩]),
  (10, [⟨0, 2778, 10, false, 1338⟩, ⟨1, 30290, 4, false, 1338⟩, ⟨2, 17880, 3, false, 2762⟩, ⟨3, 25290, 11, false, 2762⟩, ⟨5, 26586, 5, false, 1388⟩, ⟨6, 31008, 4, false, 786⟩, ⟨7, 26012, 11, false, 17900⟩, ⟨8, 4562, 10, false, 786⟩, ⟨10, 4370, 10, true, 68⟩, ⟨11, 30482, 15, true, 68⟩, ⟨12, 17610, 3, false, 1388⟩, ⟨13, 25818, 5, false, 1032⟩, ⟨14, 20090, 8, false, 1052⟩, ⟨15, 2250, 3, false, 1032⟩, ⟨18, 2448, 9, false, 290⟩, ⟨26, 2448, 9, false, 290⟩, ⟨31, 26180, 15, false, 1028⟩, ⟨36, 19532, 13, true, 1412⟩, ⟨38, 31560, 8, false, 290⟩, ⟨56, 4386, 7, true, 68⟩, ⟨87, 290, 0, false, 290⟩, ⟨88, 16530, 3, true, 1412⟩, ⟨97, 34562, 1, false, 290⟩, ⟨101, 3174, 5, true, 358⟩, ⟨103, 31793, 7, true, 903⟩, ⟨104, 27666, 5, true, 1412⟩])
]

def depthFiveADPBQColumnBlock395 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock395 depthFiveADPBQColumnExceptions395

private theorem depthFiveADPBQColumnBlock395_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 395 depthFiveADMHQColumnBlock395 depthFiveADPBQColumnExceptions395 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock395_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 395 depthFiveADPBQColumnBlock395 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock395_checked depthFiveADPBQColumnBlock395_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
