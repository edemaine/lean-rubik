module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart136
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions544 : ADPBQColumnExceptions := [
  (44, [⟨0, 15849, 5, false, 5900⟩, ⟨1, 28041, 4, false, 7415⟩, ⟨2, 9, 0, false, 9⟩, ⟨3, 34860, 4, false, 5900⟩, ⟨4, 12, 1, false, 4⟩, ⟨5, 297, 0, false, 297⟩, ⟨6, 28044, 1, false, 28036⟩, ⟨7, 34857, 2, false, 17615⟩, ⟨8, 15852, 3, false, 1460⟩, ⟨9, 684, 2, true, 436⟩, ⟨10, 27660, 6, true, 1382⟩, ⟨11, 16524, 12, true, 1382⟩, ⟨12, 34569, 13, false, 297⟩, ⟨13, 16137, 9, true, 6069⟩, ⟨14, 27372, 1, true, 436⟩, ⟨15, 35241, 3, true, 6069⟩, ⟨20, 4380, 7, false, 1460⟩, ⟨22, 297, 0, false, 297⟩, ⟨23, 5000, 0, true, 1382⟩, ⟨47, 19520, 13, true, 1387⟩, ⟨53, 26168, 6, false, 297⟩, ⟨58, 25809, 2, true, 2241⟩, ⟨64, 2461, 0, true, 1387⟩, ⟨68, 19520, 13, true, 1387⟩, ⟨77, 35241, 3, true, 6069⟩, ⟨84, 17893, 12, true, 1387⟩]),
  (50, [⟨0, 15842, 8, false, 740⟩, ⟨1, 28034, 12, false, 17954⟩, ⟨2, 2, 0, false, 2⟩, ⟨3, 34866, 2, false, 15932⟩, ⟨4, 18, 11, false, 2⟩, ⟨5, 290, 0, false, 290⟩, ⟨7, 34850, 10, false, 15932⟩, ⟨8, 15858, 3, false, 740⟩, ⟨9, 690, 12, false, 330⟩, ⟨10, 27666, 5, true, 1412⟩, ⟨11, 16530, 3, true, 1412⟩, ⟨12, 34562, 1, false, 290⟩, ⟨14, 27378, 14, false, 330⟩, ⟨15, 35234, 4, false, 1028⟩, ⟨20, 4386, 7, true, 68⟩, ⟨21, 2, 0, false, 2⟩, ⟨22, 290, 0, false, 290⟩, ⟨28, 17594, 9, false, 1388⟩, ⟨29, 290, 0, false, 290⟩, ⟨32, 2, 0, false, 2⟩, ⟨39, 25508, 11, true, 1412⟩, ⟨47, 19532, 13, true, 1412⟩, ⟨107, 32386, 3, true, 6427⟩]),
  (58, [⟨0, 15908, 0, false, 15908⟩, ⟨1, 28026, 14, true, 1388⟩, ⟨2, 68, 0, false, 68⟩, ⟨3, 34874, 10, false, 15908⟩, ⟨4, 72, 0, false, 72⟩, ⟨5, 260, 11, false, 68⟩, ⟨6, 27960, 1, false, 2832⟩, ⟨7, 34820, 15, true, 1388⟩, ⟨8, 15912, 3, false, 68⟩, ⟨9, 600, 2, false, 72⟩, ⟨10, 27674, 6, true, 1388⟩, ⟨11, 16440, 8, false, 68⟩, ⟨12, 34628, 7, true, 1388⟩, ⟨14, 27432, 6, false, 2832⟩, ⟨15, 35226, 2, false, 15908⟩, ⟨20, 4394, 10, false, 68⟩, ⟨23, 4968, 4, false, 68⟩, ⟨24, 28026, 14, true, 1388⟩, ⟨26, 26540, 1, true, 1388⟩, ⟨30, 30552, 12, false, 68⟩, ⟨36, 30552, 12, false, 68⟩, ⟨38, 17586, 5, true, 1388⟩, ⟨39, 25442, 15, false, 68⟩, ⟨41, 17372, 13, true, 1388⟩, ⟨53, 26210, 9, true, 1388⟩, ⟨56, 25442, 15, false, 68⟩, ⟨62, 4394, 10, false, 68⟩, ⟨63, 30858, 2, false, 68⟩, ⟨64, 2492, 0, true, 1388⟩, ⟨71, 17372, 13, true, 1388⟩, ⟨73, 16100, 8, false, 15908⟩, ⟨95, 4628, 10, true, 1388⟩, ⟨101, 7179, 8, false, 995⟩, ⟨103, 39936, 14, false, 754⟩, ⟨107, 32355, 4, false, 923⟩, ⟨116, 30548, 2, true, 1388⟩, ⟨117, 28397, 15, true, 6932⟩])
]

def depthFiveADPBQColumnBlock544 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock544 depthFiveADPBQColumnExceptions544

private theorem depthFiveADPBQColumnBlock544_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 544 depthFiveADMHQColumnBlock544 depthFiveADPBQColumnExceptions544 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock544_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 544 depthFiveADPBQColumnBlock544 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock544_checked depthFiveADPBQColumnBlock544_reuse

def depthFiveADPBQColumnExceptions545 : ADPBQColumnExceptions := [
  (10, [⟨0, 15888, 5, true, 68⟩, ⟨1, 28010, 1, false, 17954⟩, ⟨2, 48, 10, false, 2⟩, ⟨3, 34890, 12, false, 1388⟩, ⟨4, 92, 0, true, 68⟩, ⟨6, 27980, 15, false, 1388⟩, ⟨7, 34800, 12, false, 740⟩, ⟨8, 15932, 0, false, 15932⟩, ⟨9, 620, 11, true, 68⟩, ⟨10, 27690, 8, false, 17954⟩, ⟨12, 34608, 4, false, 740⟩, ⟨13, 16080, 9, true, 68⟩, ⟨14, 27452, 7, false, 1388⟩, ⟨15, 35210, 4, false, 1388⟩, ⟨26, 26520, 15, false, 1032⟩, ⟨28, 17570, 6, false, 1052⟩, ⟨34, 15888, 5, true, 68⟩, ⟨98, 13152, 4, true, 1422⟩, ⟨101, 7186, 5, false, 927⟩, ⟨103, 39956, 0, true, 7124⟩, ⟨117, 28405, 2, true, 7659⟩, ⟨119, 7252, 7, true, 202⟩, ⟨120, 6658, 5, false, 999⟩])
]

def depthFiveADPBQColumnBlock545 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock545 depthFiveADPBQColumnExceptions545

private theorem depthFiveADPBQColumnBlock545_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 545 depthFiveADMHQColumnBlock545 depthFiveADPBQColumnExceptions545 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock545_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 545 depthFiveADPBQColumnBlock545 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock545_checked depthFiveADPBQColumnBlock545_reuse

def depthFiveADPBQColumnExceptions546 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock546 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock546 depthFiveADPBQColumnExceptions546

private theorem depthFiveADPBQColumnBlock546_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 546 depthFiveADMHQColumnBlock546 depthFiveADPBQColumnExceptions546 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock546_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 546 depthFiveADPBQColumnBlock546 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock546_checked depthFiveADPBQColumnBlock546_reuse

def depthFiveADPBQColumnExceptions547 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock547 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock547 depthFiveADPBQColumnExceptions547

private theorem depthFiveADPBQColumnBlock547_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 547 depthFiveADMHQColumnBlock547 depthFiveADPBQColumnExceptions547 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock547_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 547 depthFiveADPBQColumnBlock547 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock547_checked depthFiveADPBQColumnBlock547_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
