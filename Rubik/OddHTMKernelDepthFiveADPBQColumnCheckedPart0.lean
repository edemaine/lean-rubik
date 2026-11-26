module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart0
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions0 : ADPBQColumnExceptions := [
  (2, [⟨1, 18, 11, false, 2⟩, ⟨4, 34850, 10, false, 15932⟩, ⟨5, 16514, 8, true, 1412⟩, ⟨6, 15858, 3, false, 740⟩, ⟨8, 34866, 2, false, 15932⟩, ⟨9, 16146, 14, false, 1028⟩, ⟨10, 34578, 13, false, 290⟩, ⟨11, 306, 11, false, 290⟩, ⟨12, 27650, 9, true, 1412⟩, ⟨13, 674, 4, false, 330⟩, ⟨14, 35250, 12, false, 1028⟩, ⟨15, 27362, 6, false, 330⟩, ⟨16, 2, 0, false, 2⟩, ⟨36, 4370, 10, true, 68⟩, ⟨38, 26586, 5, false, 1388⟩, ⟨39, 19512, 3, false, 290⟩, ⟨40, 306, 11, false, 290⟩, ⟨42, 306, 11, false, 290⟩, ⟨64, 31580, 1, true, 1412⟩, ⟨67, 27650, 9, true, 1412⟩, ⟨101, 13291, 2, true, 5229⟩, ⟨103, 6532, 14, true, 41⟩]),
  (4, [⟨0, 28036, 0, false, 28036⟩, ⟨1, 23, 1, false, 9⟩, ⟨2, 28055, 6, false, 7415⟩, ⟨3, 4, 0, false, 4⟩, ⟨4, 34852, 6, false, 5900⟩, ⟨5, 16516, 4, true, 1382⟩, ⟨6, 15863, 3, false, 5900⟩, ⟨7, 15844, 5, false, 1460⟩, ⟨8, 34871, 7, false, 17615⟩, ⟨9, 16151, 2, true, 6069⟩, ⟨10, 34583, 1, false, 297⟩, ⟨11, 311, 11, false, 297⟩, ⟨12, 27652, 14, true, 1382⟩, ⟨13, 676, 0, true, 436⟩, ⟨14, 35255, 8, true, 6069⟩, ⟨15, 27364, 7, true, 436⟩, ⟨23, 26165, 1, true, 1382⟩, ⟨25, 4, 0, false, 4⟩, ⟨26, 17615, 0, false, 17615⟩, ⟨29, 16516, 4, true, 1382⟩, ⟨33, 26165, 1, true, 1382⟩, ⟨50, 25823, 1, false, 2241⟩, ⟨53, 4997, 4, false, 297⟩, ⟨60, 27652, 14, true, 1382⟩])
]

def depthFiveADPBQColumnBlock0 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock0 depthFiveADPBQColumnExceptions0

private theorem depthFiveADPBQColumnBlock0_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 0 depthFiveADMHQColumnBlock0 depthFiveADPBQColumnExceptions0 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock0_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 0 depthFiveADPBQColumnBlock0 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock0_checked depthFiveADPBQColumnBlock0_reuse

def depthFiveADPBQColumnExceptions1 : ADPBQColumnExceptions := [
  (8, [⟨1, 68, 0, false, 68⟩, ⟨2, 28026, 14, true, 1388⟩, ⟨3, 72, 0, false, 72⟩, ⟨4, 34874, 10, false, 15908⟩, ⟨5, 16440, 8, false, 68⟩, ⟨6, 15908, 0, false, 15908⟩, ⟨8, 34820, 15, true, 1388⟩, ⟨10, 34628, 7, true, 1388⟩, ⟨11, 260, 11, false, 68⟩, ⟨12, 27674, 6, true, 1388⟩, ⟨13, 600, 2, false, 72⟩, ⟨14, 35226, 2, false, 15908⟩, ⟨15, 27432, 6, false, 2832⟩, ⟨18, 17586, 5, true, 1388⟩, ⟨20, 30552, 12, false, 68⟩, ⟨24, 68, 0, false, 68⟩, ⟨30, 4394, 10, false, 68⟩, ⟨31, 31200, 6, false, 68⟩, ⟨33, 26210, 9, true, 1388⟩, ⟨36, 4394, 10, false, 68⟩, ⟨38, 26540, 1, true, 1388⟩, ⟨58, 2226, 7, false, 68⟩, ⟨62, 30552, 12, false, 68⟩, ⟨64, 31650, 3, true, 1388⟩, ⟨98, 33118, 2, true, 6932⟩, ⟨103, 6578, 8, false, 754⟩, ⟨107, 3215, 10, true, 1167⟩, ⟨110, 26594, 4, true, 1388⟩, ⟨114, 32088, 4, false, 754⟩, ⟨115, 4240, 0, true, 2608⟩, ⟨117, 31729, 7, true, 1093⟩, ⟨119, 28258, 5, false, 995⟩]),
  (28, [⟨0, 27980, 15, false, 1388⟩, ⟨1, 48, 10, false, 2⟩, ⟨2, 28010, 1, false, 17954⟩, ⟨3, 92, 0, true, 68⟩, ⟨4, 34890, 12, false, 1388⟩, ⟨5, 16460, 9, false, 15932⟩, ⟨6, 15888, 5, true, 68⟩, ⟨7, 15932, 0, false, 15932⟩, ⟨8, 34800, 12, false, 740⟩, ⟨9, 16080, 9, true, 68⟩, ⟨11, 240, 2, false, 2⟩, ⟨13, 620, 11, true, 68⟩, ⟨14, 35210, 4, false, 1388⟩, ⟨15, 27452, 7, false, 1388⟩, ⟨20, 30572, 2, false, 1052⟩, ⟨23, 26226, 14, false, 1052⟩, ⟨25, 92, 0, true, 68⟩, ⟨28, 26520, 15, false, 1032⟩, ⟨30, 4410, 12, false, 1032⟩, ⟨50, 25848, 2, false, 1032⟩, ⟨55, 620, 11, true, 68⟩, ⟨56, 19508, 7, false, 1052⟩, ⟨74, 35210, 4, false, 1388⟩, ⟨98, 33104, 15, true, 7659⟩, ⟨101, 13256, 9, true, 1259⟩, ⟨103, 6594, 7, true, 182⟩, ⟨112, 16788, 3, true, 1943⟩, ⟨114, 32108, 13, true, 7124⟩, ⟨115, 4231, 10, false, 3596⟩, ⟨117, 31745, 7, true, 905⟩])
]

def depthFiveADPBQColumnBlock1 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock1 depthFiveADPBQColumnExceptions1

private theorem depthFiveADPBQColumnBlock1_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 1 depthFiveADMHQColumnBlock1 depthFiveADPBQColumnExceptions1 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock1_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 1 depthFiveADPBQColumnBlock1 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock1_checked depthFiveADPBQColumnBlock1_reuse

def depthFiveADPBQColumnExceptions2 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock2 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock2 depthFiveADPBQColumnExceptions2

private theorem depthFiveADPBQColumnBlock2_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 2 depthFiveADMHQColumnBlock2 depthFiveADPBQColumnExceptions2 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock2_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 2 depthFiveADPBQColumnBlock2 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock2_checked depthFiveADPBQColumnBlock2_reuse

def depthFiveADPBQColumnExceptions3 : ADPBQColumnExceptions := [
  (48, [⟨0, 27690, 8, false, 17954⟩, ⟨1, 620, 11, true, 68⟩, ⟨2, 27452, 7, false, 1388⟩, ⟨3, 240, 2, false, 2⟩, ⟨4, 34608, 4, false, 740⟩, ⟨5, 16170, 3, false, 1028⟩, ⟨6, 16460, 9, false, 15932⟩, ⟨7, 16080, 9, true, 68⟩, ⟨8, 35210, 4, false, 1388⟩, ⟨11, 650, 11, false, 330⟩, ⟨12, 27408, 9, false, 330⟩, ⟨13, 330, 0, false, 330⟩, ⟨14, 34652, 13, false, 1028⟩, ⟨15, 27600, 5, false, 330⟩, ⟨22, 16170, 3, false, 1028⟩, ⟨23, 25922, 15, false, 290⟩, ⟨35, 35210, 4, false, 1388⟩, ⟨39, 19754, 2, false, 17900⟩, ⟨41, 30330, 12, false, 290⟩, ⟨51, 16080, 9, true, 68⟩, ⟨89, 17298, 7, false, 290⟩])
]

def depthFiveADPBQColumnBlock3 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock3 depthFiveADPBQColumnExceptions3

private theorem depthFiveADPBQColumnBlock3_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 3 depthFiveADMHQColumnBlock3 depthFiveADPBQColumnExceptions3 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock3_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 3 depthFiveADPBQColumnBlock3 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock3_checked depthFiveADPBQColumnBlock3_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
