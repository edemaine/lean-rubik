module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart61
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions244 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock244 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock244 depthFiveADPBQColumnExceptions244

private theorem depthFiveADPBQColumnBlock244_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 244 depthFiveADMHQColumnBlock244 depthFiveADPBQColumnExceptions244 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock244_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 244 depthFiveADPBQColumnBlock244 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock244_checked depthFiveADPBQColumnBlock244_reuse

def depthFiveADPBQColumnExceptions245 : ADPBQColumnExceptions := [
  (58, [⟨0, 32468, 7, true, 1412⟩, ⟨1, 15362, 9, false, 786⟩, ⟨3, 15738, 2, false, 290⟩, ⟨4, 30194, 4, true, 1412⟩, ⟨6, 962, 6, false, 290⟩, ⟨7, 1338, 0, false, 1338⟩, ⟨9, 25922, 15, false, 290⟩, ⟨10, 19754, 2, false, 17900⟩, ⟨12, 2808, 10, false, 2762⟩, ⟨13, 30330, 12, false, 290⟩, ⟨14, 4652, 10, true, 1412⟩, ⟨15, 17946, 14, true, 1412⟩, ⟨26, 32402, 13, false, 330⟩, ⟨31, 1392, 3, false, 330⟩, ⟨44, 1392, 3, false, 330⟩, ⟨98, 2615, 10, true, 2361⟩, ⟨101, 33242, 4, false, 1182⟩, ⟨107, 8088, 5, false, 33⟩, ⟨117, 37412, 12, false, 6814⟩])
]

def depthFiveADPBQColumnBlock245 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock245 depthFiveADPBQColumnExceptions245

private theorem depthFiveADPBQColumnBlock245_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 245 depthFiveADMHQColumnBlock245 depthFiveADPBQColumnExceptions245 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock245_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 245 depthFiveADPBQColumnBlock245 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock245_checked depthFiveADPBQColumnBlock245_reuse

def depthFiveADPBQColumnExceptions246 : ADPBQColumnExceptions := [
  (24, [⟨1, 15452, 11, false, 1388⟩, ⟨2, 32640, 6, true, 68⟩, ⟨3, 15768, 11, false, 1032⟩, ⟨5, 31008, 4, false, 786⟩, ⟨6, 1052, 0, false, 1052⟩, ⟨7, 1368, 4, true, 68⟩, ⟨8, 29588, 13, false, 1388⟩, ⟨9, 26012, 11, false, 17900⟩, ⟨10, 19700, 3, false, 17900⟩, ⟨11, 25290, 11, false, 2762⟩, ⟨12, 2778, 10, false, 1338⟩, ⟨13, 30290, 4, false, 1338⟩, ⟨15, 17880, 3, false, 2762⟩, ⟨23, 16530, 3, true, 1412⟩, ⟨24, 15452, 11, false, 1388⟩, ⟨32, 32640, 6, true, 68⟩, ⟨33, 16530, 3, true, 1412⟩, ⟨44, 1388, 0, false, 1388⟩, ⟨49, 34562, 1, false, 290⟩, ⟨53, 34562, 1, false, 290⟩, ⟨54, 29568, 14, true, 68⟩, ⟨81, 19532, 13, true, 1412⟩, ⟨82, 31560, 8, false, 290⟩, ⟨83, 19532, 13, true, 1412⟩, ⟨90, 2448, 9, false, 290⟩, ⟨91, 2448, 9, false, 290⟩, ⟨101, 33332, 13, false, 6116⟩, ⟨114, 2043, 10, true, 184⟩]),
  (44, [⟨1, 15432, 12, true, 68⟩, ⟨2, 32660, 1, false, 1388⟩, ⟨5, 31028, 8, false, 17900⟩, ⟨6, 1032, 0, false, 1032⟩, ⟨7, 1388, 0, false, 1388⟩, ⟨9, 25992, 8, false, 2762⟩, ⟨10, 19680, 12, false, 786⟩, ⟨11, 25274, 2, false, 1338⟩, ⟨12, 2762, 0, false, 2762⟩, ⟨13, 30306, 2, false, 786⟩, ⟨14, 4578, 12, false, 1338⟩, ⟨15, 17900, 0, false, 17900⟩, ⟨21, 32660, 1, false, 1388⟩, ⟨23, 16514, 8, true, 1412⟩, ⟨32, 32660, 1, false, 1388⟩, ⟨33, 16514, 8, true, 1412⟩, ⟨35, 29568, 14, true, 68⟩, ⟨39, 35250, 12, false, 1028⟩, ⟨41, 306, 11, false, 290⟩, ⟨43, 19680, 12, false, 786⟩, ⟨60, 2762, 0, false, 2762⟩, ⟨66, 4578, 12, false, 1338⟩, ⟨67, 2762, 0, false, 2762⟩, ⟨80, 19512, 3, false, 290⟩, ⟨83, 19512, 3, false, 290⟩, ⟨84, 25488, 5, false, 290⟩, ⟨89, 2468, 0, true, 1412⟩, ⟨90, 2468, 0, true, 1412⟩]),
  (48, [⟨0, 32402, 13, false, 330⟩, ⟨1, 15428, 11, false, 1028⟩, ⟨3, 15792, 8, false, 330⟩, ⟨4, 30186, 5, false, 1028⟩, ⟨5, 31032, 3, true, 68⟩, ⟨6, 1028, 0, false, 1028⟩, ⟨7, 1392, 3, false, 330⟩, ⟨8, 29538, 1, false, 330⟩, ⟨9, 25988, 1, false, 15932⟩, ⟨10, 19746, 14, false, 1388⟩, ⟨11, 25220, 1, true, 68⟩, ⟨12, 2852, 10, false, 1388⟩, ⟨13, 30240, 12, false, 2⟩, ⟨15, 17954, 0, false, 17954⟩, ⟨18, 32468, 7, true, 1412⟩, ⟨20, 15738, 2, false, 290⟩, ⟨24, 15428, 11, false, 1028⟩, ⟨31, 1338, 0, false, 1338⟩, ⟨34, 32402, 13, false, 330⟩, ⟨60, 2852, 10, false, 1388⟩, ⟨94, 15186, 14, false, 290⟩])
]

def depthFiveADPBQColumnBlock246 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock246 depthFiveADPBQColumnExceptions246

private theorem depthFiveADPBQColumnBlock246_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 246 depthFiveADMHQColumnBlock246 depthFiveADPBQColumnExceptions246 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock246_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 246 depthFiveADPBQColumnBlock246 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock246_checked depthFiveADPBQColumnBlock246_reuse

def depthFiveADPBQColumnExceptions247 : ADPBQColumnExceptions := [
  (34, [⟨1, 15858, 3, false, 740⟩, ⟨2, 34850, 10, false, 15932⟩, ⟨4, 28050, 4, false, 17954⟩, ⟨5, 34562, 1, false, 290⟩, ⟨6, 18, 11, false, 2⟩, ⟨7, 2, 0, false, 2⟩, ⟨9, 27378, 14, false, 330⟩, ⟨10, 16530, 3, true, 1412⟩, ⟨11, 27666, 5, true, 1412⟩, ⟨12, 290, 0, false, 290⟩, ⟨14, 690, 12, false, 330⟩, ⟨15, 16130, 6, false, 1028⟩, ⟨22, 34562, 1, false, 290⟩, ⟨24, 15858, 3, false, 740⟩, ⟨26, 30498, 2, true, 68⟩, ⟨29, 34562, 1, false, 290⟩, ⟨30, 26570, 8, false, 1388⟩, ⟨40, 27666, 5, true, 1412⟩, ⟨42, 27666, 5, true, 1412⟩, ⟨43, 16530, 3, true, 1412⟩, ⟨47, 2448, 9, false, 290⟩, ⟨72, 19532, 13, true, 1412⟩, ⟨103, 26044, 8, false, 1467⟩]),
  (41, [⟨0, 34860, 4, false, 5900⟩, ⟨1, 15852, 3, false, 1460⟩, ⟨3, 15849, 5, false, 5900⟩, ⟨4, 28044, 1, false, 28036⟩, ⟨5, 34569, 13, false, 297⟩, ⟨6, 12, 1, false, 4⟩, ⟨7, 9, 0, false, 9⟩, ⟨8, 28041, 4, false, 7415⟩, ⟨9, 27372, 1, true, 436⟩, ⟨10, 16524, 12, true, 1382⟩, ⟨11, 27660, 6, true, 1382⟩, ⟨12, 297, 0, false, 297⟩, ⟨13, 35241, 3, true, 6069⟩, ⟨14, 684, 2, true, 436⟩, ⟨15, 16137, 9, true, 6069⟩, ⟨34, 34860, 4, false, 5900⟩, ⟨35, 28041, 4, false, 7415⟩, ⟨43, 16524, 12, true, 1382⟩, ⟨47, 2461, 0, true, 1387⟩, ⟨54, 25809, 2, true, 2241⟩, ⟨58, 31284, 3, false, 3647⟩, ⟨61, 27372, 1, true, 436⟩, ⟨64, 19520, 13, true, 1387⟩, ⟨73, 35241, 3, true, 6069⟩, ⟨80, 17893, 12, true, 1387⟩]),
  (55, [⟨0, 34852, 6, false, 5900⟩, ⟨1, 15844, 5, false, 1460⟩, ⟨2, 34871, 7, false, 17615⟩, ⟨3, 15863, 3, false, 5900⟩, ⟨4, 28036, 0, false, 28036⟩, ⟨5, 34583, 1, false, 297⟩, ⟨6, 4, 0, false, 4⟩, ⟨7, 23, 1, false, 9⟩, ⟨8, 28055, 6, false, 7415⟩, ⟨9, 27364, 7, true, 436⟩, ⟨10, 16516, 4, true, 1382⟩, ⟨11, 27652, 14, true, 1382⟩, ⟨12, 311, 11, false, 297⟩, ⟨13, 35255, 8, true, 6069⟩, ⟨14, 676, 0, true, 436⟩, ⟨15, 16151, 2, true, 6069⟩, ⟨19, 15844, 5, false, 1460⟩, ⟨28, 4372, 4, false, 9⟩, ⟨35, 28055, 6, false, 7415⟩, ⟨37, 28036, 0, false, 28036⟩, ⟨40, 27652, 14, true, 1382⟩, ⟨43, 16516, 4, true, 1382⟩, ⟨44, 2255, 7, true, 2241⟩, ⟨49, 30934, 11, true, 1382⟩, ⟨73, 35255, 8, true, 6069⟩, ⟨75, 20092, 5, false, 3647⟩, ⟨77, 16151, 2, true, 6069⟩, ⟨83, 17902, 14, true, 1387⟩])
]

def depthFiveADPBQColumnBlock247 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock247 depthFiveADPBQColumnExceptions247

private theorem depthFiveADPBQColumnBlock247_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 247 depthFiveADMHQColumnBlock247 depthFiveADPBQColumnExceptions247 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock247_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 247 depthFiveADPBQColumnBlock247 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock247_checked depthFiveADPBQColumnBlock247_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
