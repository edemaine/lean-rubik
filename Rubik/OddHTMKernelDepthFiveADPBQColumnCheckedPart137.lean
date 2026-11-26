module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart137
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions548 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock548 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock548 depthFiveADPBQColumnExceptions548

private theorem depthFiveADPBQColumnBlock548_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 548 depthFiveADMHQColumnBlock548 depthFiveADPBQColumnExceptions548 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock548_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 548 depthFiveADPBQColumnBlock548 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock548_checked depthFiveADPBQColumnBlock548_reuse

def depthFiveADPBQColumnExceptions549 : ADPBQColumnExceptions := [
  (44, [⟨1, 27600, 5, false, 330⟩, ⟨2, 330, 0, false, 330⟩, ⟨3, 35180, 1, false, 1028⟩, ⟨4, 650, 11, false, 330⟩, ⟨5, 92, 0, true, 68⟩, ⟨6, 27408, 9, false, 330⟩, ⟨7, 34652, 13, false, 1028⟩, ⟨8, 16490, 8, false, 1028⟩, ⟨9, 48, 10, false, 2⟩, ⟨10, 27980, 15, false, 1388⟩, ⟨11, 15888, 5, true, 68⟩, ⟨12, 34890, 12, false, 1388⟩, ⟨14, 28010, 1, false, 17954⟩, ⟨18, 26234, 6, true, 1412⟩, ⟨20, 4922, 4, false, 290⟩, ⟨24, 27600, 5, false, 330⟩, ⟨26, 26234, 6, true, 1412⟩, ⟨27, 650, 11, false, 330⟩, ⟨39, 25892, 2, false, 1388⟩, ⟨40, 15888, 5, true, 68⟩, ⟨92, 17946, 14, true, 1412⟩])
]

def depthFiveADPBQColumnBlock549 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock549 depthFiveADPBQColumnExceptions549

private theorem depthFiveADPBQColumnBlock549_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 549 depthFiveADMHQColumnBlock549 depthFiveADPBQColumnExceptions549 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock549_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 549 depthFiveADPBQColumnBlock549 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock549_checked depthFiveADPBQColumnBlock549_reuse

def depthFiveADPBQColumnExceptions550 : ADPBQColumnExceptions := [
  (10, [⟨0, 16080, 9, true, 68⟩, ⟨1, 27690, 8, false, 17954⟩, ⟨2, 240, 2, false, 2⟩, ⟨4, 620, 11, true, 68⟩, ⟨5, 48, 10, false, 2⟩, ⟨6, 27452, 7, false, 1388⟩, ⟨7, 34608, 4, false, 740⟩, ⟨9, 92, 0, true, 68⟩, ⟨10, 28010, 1, false, 17954⟩, ⟨12, 34800, 12, false, 740⟩, ⟨13, 15888, 5, true, 68⟩, ⟨14, 27980, 15, false, 1388⟩, ⟨15, 34890, 12, false, 1388⟩, ⟨18, 26226, 14, false, 1052⟩, ⟨28, 17352, 7, false, 1032⟩, ⟨98, 13256, 9, true, 1259⟩, ⟨101, 6858, 5, false, 747⟩, ⟨103, 39797, 8, true, 1355⟩, ⟨107, 32108, 13, true, 7124⟩, ⟨114, 14619, 8, false, 999⟩, ⟨115, 23598, 6, true, 2359⟩, ⟨119, 7536, 14, true, 1422⟩, ⟨120, 6594, 7, true, 182⟩]),
  (26, [⟨1, 27674, 6, true, 1388⟩, ⟨2, 260, 11, false, 68⟩, ⟨3, 35226, 2, false, 15908⟩, ⟨4, 600, 2, false, 72⟩, ⟨5, 68, 0, false, 68⟩, ⟨6, 27432, 6, false, 2832⟩, ⟨7, 34628, 7, true, 1388⟩, ⟨8, 16440, 8, false, 68⟩, ⟨10, 28026, 14, true, 1388⟩, ⟨11, 15912, 3, false, 68⟩, ⟨12, 34820, 15, true, 1388⟩, ⟨13, 15908, 0, false, 15908⟩, ⟨14, 27960, 1, false, 2832⟩, ⟨15, 34874, 10, false, 15908⟩, ⟨17, 16100, 8, false, 15908⟩, ⟨20, 4968, 4, false, 68⟩, ⟨22, 68, 0, false, 68⟩, ⟨23, 4394, 10, false, 68⟩, ⟨25, 35226, 2, false, 15908⟩, ⟨26, 26210, 9, true, 1388⟩, ⟨30, 30858, 2, false, 68⟩, ⟨33, 4394, 10, false, 68⟩, ⟨36, 30858, 2, false, 68⟩, ⟨41, 17586, 5, true, 1388⟩, ⟨47, 20114, 8, true, 1388⟩, ⟨52, 25442, 15, false, 68⟩, ⟨54, 31650, 3, true, 1388⟩, ⟨63, 30552, 12, false, 68⟩, ⟨71, 17586, 5, true, 1388⟩, ⟨81, 26594, 4, true, 1388⟩, ⟨98, 13270, 14, false, 995⟩, ⟨99, 25968, 5, false, 68⟩, ⟨101, 6842, 9, true, 1093⟩, ⟨107, 32088, 4, false, 754⟩, ⟨114, 14626, 5, false, 923⟩]),
  (34, [⟨0, 16130, 6, false, 1028⟩, ⟨1, 27666, 5, true, 1412⟩, ⟨2, 290, 0, false, 290⟩, ⟨3, 35234, 4, false, 1028⟩, ⟨4, 690, 12, false, 330⟩, ⟨5, 2, 0, false, 2⟩, ⟨6, 27378, 14, false, 330⟩, ⟨7, 34562, 1, false, 290⟩, ⟨8, 16530, 3, true, 1412⟩, ⟨9, 18, 11, false, 2⟩, ⟨11, 15858, 3, false, 740⟩, ⟨13, 15842, 8, false, 740⟩, ⟨15, 34866, 2, false, 15932⟩, ⟨16, 35234, 4, false, 1028⟩, ⟨19, 27666, 5, true, 1412⟩, ⟨21, 290, 0, false, 290⟩, ⟨22, 2, 0, false, 2⟩, ⟨24, 27666, 5, true, 1412⟩, ⟨31, 19532, 13, true, 1412⟩, ⟨32, 290, 0, false, 290⟩, ⟨44, 19532, 13, true, 1412⟩, ⟨117, 28277, 8, false, 1887⟩]),
  (41, [⟨0, 16137, 9, true, 6069⟩, ⟨1, 27660, 6, true, 1382⟩, ⟨2, 297, 0, false, 297⟩, ⟨3, 35241, 3, true, 6069⟩, ⟨4, 684, 2, true, 436⟩, ⟨5, 9, 0, false, 9⟩, ⟨6, 27372, 1, true, 436⟩, ⟨7, 34569, 13, false, 297⟩, ⟨8, 16524, 12, true, 1382⟩, ⟨9, 12, 1, false, 4⟩, ⟨10, 28041, 4, false, 7415⟩, ⟨11, 15852, 3, false, 1460⟩, ⟨12, 34857, 2, false, 17615⟩, ⟨13, 15849, 5, false, 5900⟩, ⟨14, 28044, 1, false, 28036⟩, ⟨15, 34860, 4, false, 5900⟩, ⟨16, 35241, 3, true, 6069⟩, ⟨18, 26168, 6, false, 297⟩, ⟨20, 5000, 0, true, 1382⟩, ⟨23, 4380, 7, false, 1460⟩, ⟨26, 26168, 6, false, 297⟩, ⟨28, 17341, 13, true, 1382⟩, ⟨39, 25809, 2, true, 2241⟩, ⟨44, 19520, 13, true, 1387⟩, ⟨50, 2461, 0, true, 1387⟩, ⟨97, 17893, 12, true, 1387⟩])
]

def depthFiveADPBQColumnBlock550 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock550 depthFiveADPBQColumnExceptions550

private theorem depthFiveADPBQColumnBlock550_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 550 depthFiveADMHQColumnBlock550 depthFiveADPBQColumnExceptions550 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock550_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 550 depthFiveADPBQColumnBlock550 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock550_checked depthFiveADPBQColumnBlock550_reuse

def depthFiveADPBQColumnExceptions551 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock551 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock551 depthFiveADPBQColumnExceptions551

private theorem depthFiveADPBQColumnBlock551_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 551 depthFiveADMHQColumnBlock551 depthFiveADPBQColumnExceptions551 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock551_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 551 depthFiveADPBQColumnBlock551 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock551_checked depthFiveADPBQColumnBlock551_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
