module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart109
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions436 : ADPBQColumnExceptions := [
  (56, [⟨1, 34820, 15, true, 1388⟩, ⟨3, 27960, 1, false, 2832⟩, ⟨4, 15908, 0, false, 15908⟩, ⟨5, 27674, 6, true, 1388⟩, ⟨6, 34874, 10, false, 15908⟩, ⟨7, 28026, 14, true, 1388⟩, ⟨8, 68, 0, false, 68⟩, ⟨9, 35226, 2, false, 15908⟩, ⟨10, 260, 11, false, 68⟩, ⟨11, 34628, 7, true, 1388⟩, ⟨12, 16440, 8, false, 68⟩, ⟨13, 27432, 6, false, 2832⟩, ⟨14, 16100, 8, false, 15908⟩, ⟨15, 600, 2, false, 72⟩, ⟨18, 4394, 10, false, 68⟩, ⟨19, 34820, 15, true, 1388⟩, ⟨20, 26540, 1, true, 1388⟩, ⟨24, 34820, 15, true, 1388⟩, ⟨28, 30552, 12, false, 68⟩, ⟨36, 17586, 5, true, 1388⟩, ⟨38, 30552, 12, false, 68⟩, ⟨39, 2492, 0, true, 1388⟩, ⟨41, 26210, 9, true, 1388⟩, ⟨56, 2492, 0, true, 1388⟩, ⟨62, 26540, 1, true, 1388⟩, ⟨64, 25442, 15, false, 68⟩, ⟨71, 26210, 9, true, 1388⟩, ⟨98, 6842, 9, true, 1093⟩, ⟨101, 4521, 10, false, 3405⟩, ⟨103, 32935, 2, true, 6229⟩, ⟨106, 17970, 12, true, 1388⟩, ⟨107, 14626, 5, false, 923⟩, ⟨114, 7827, 11, true, 6229⟩, ⟨115, 10452, 15, true, 40⟩, ⟨117, 7556, 11, true, 6932⟩, ⟨119, 36331, 3, false, 3405⟩])
]

def depthFiveADPBQColumnBlock436 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock436 depthFiveADPBQColumnExceptions436

private theorem depthFiveADPBQColumnBlock436_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 436 depthFiveADMHQColumnBlock436 depthFiveADPBQColumnExceptions436 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock436_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 436 depthFiveADPBQColumnBlock436 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock436_checked depthFiveADPBQColumnBlock436_reuse

def depthFiveADPBQColumnExceptions437 : ADPBQColumnExceptions := [
  (12, [⟨0, 92, 0, true, 68⟩, ⟨1, 34800, 12, false, 740⟩, ⟨3, 27980, 15, false, 1388⟩, ⟨4, 15888, 5, true, 68⟩, ⟨5, 27690, 8, false, 17954⟩, ⟨6, 34890, 12, false, 1388⟩, ⟨8, 48, 10, false, 2⟩, ⟨9, 35210, 4, false, 1388⟩, ⟨10, 240, 2, false, 2⟩, ⟨11, 34608, 4, false, 740⟩, ⟨13, 27452, 7, false, 1388⟩, ⟨15, 620, 11, true, 68⟩, ⟨20, 26520, 15, false, 1032⟩, ⟨23, 30842, 4, false, 1032⟩, ⟨25, 27980, 15, false, 1388⟩, ⟨28, 30572, 2, false, 1052⟩, ⟨30, 17570, 6, false, 1052⟩, ⟨44, 25848, 2, false, 1032⟩, ⟨47, 31634, 4, false, 1052⟩, ⟨55, 27452, 7, false, 1388⟩, ⟨65, 35210, 4, false, 1388⟩, ⟨98, 6858, 5, false, 747⟩, ⟨101, 4516, 10, true, 202⟩, ⟨103, 32944, 6, false, 5849⟩, ⟨107, 14619, 8, false, 999⟩, ⟨112, 21425, 10, false, 7409⟩, ⟨114, 7834, 14, false, 2747⟩, ⟨115, 10463, 11, false, 1473⟩, ⟨117, 7536, 14, true, 1422⟩, ⟨119, 36326, 2, true, 9747⟩]),
  (42, [⟨0, 48, 10, false, 2⟩, ⟨1, 34890, 12, false, 1388⟩, ⟨2, 15888, 5, true, 68⟩, ⟨3, 28010, 1, false, 17954⟩, ⟨5, 27600, 5, false, 330⟩, ⟨6, 34800, 12, false, 740⟩, ⟨7, 27980, 15, false, 1388⟩, ⟨8, 92, 0, true, 68⟩, ⟨10, 330, 0, false, 330⟩, ⟨11, 34652, 13, false, 1028⟩, ⟨12, 16490, 8, false, 1028⟩, ⟨13, 27408, 9, false, 330⟩, ⟨14, 16170, 3, false, 1028⟩, ⟨15, 650, 11, false, 330⟩, ⟨19, 34890, 12, false, 1388⟩, ⟨23, 30908, 2, true, 1412⟩, ⟨33, 30908, 2, true, 1412⟩, ⟨45, 330, 0, false, 330⟩, ⟨46, 92, 0, true, 68⟩, ⟨50, 31250, 6, false, 1388⟩, ⟨80, 30330, 12, false, 290⟩])
]

def depthFiveADPBQColumnBlock437 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock437 depthFiveADPBQColumnExceptions437

private theorem depthFiveADPBQColumnBlock437_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 437 depthFiveADMHQColumnBlock437 depthFiveADPBQColumnExceptions437 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock437_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 437 depthFiveADPBQColumnBlock437 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock437_checked depthFiveADPBQColumnBlock437_reuse

def depthFiveADPBQColumnExceptions438 : ADPBQColumnExceptions := [
  (2, [⟨0, 2, 0, false, 2⟩, ⟨2, 15842, 8, false, 740⟩, ⟨4, 15858, 3, false, 740⟩, ⟨5, 27650, 9, true, 1412⟩, ⟨8, 18, 11, false, 2⟩, ⟨9, 35250, 12, false, 1028⟩, ⟨10, 306, 11, false, 290⟩, ⟨11, 34578, 13, false, 290⟩, ⟨12, 16514, 8, true, 1412⟩, ⟨13, 27362, 6, false, 330⟩, ⟨14, 16146, 14, false, 1028⟩, ⟨15, 674, 4, false, 330⟩, ⟨29, 27650, 9, true, 1412⟩, ⟨36, 17610, 3, false, 1388⟩, ⟨39, 2468, 0, true, 1412⟩, ⟨40, 34578, 13, false, 290⟩, ⟨42, 34578, 13, false, 290⟩, ⟨45, 306, 11, false, 290⟩, ⟨114, 7918, 5, false, 1887⟩]),
  (4, [⟨0, 4, 0, false, 4⟩, ⟨1, 34871, 7, false, 17615⟩, ⟨2, 15844, 5, false, 1460⟩, ⟨3, 28036, 0, false, 28036⟩, ⟨4, 15863, 3, false, 5900⟩, ⟨5, 27652, 14, true, 1382⟩, ⟨6, 34852, 6, false, 5900⟩, ⟨7, 28055, 6, false, 7415⟩, ⟨8, 23, 1, false, 9⟩, ⟨9, 35255, 8, true, 6069⟩, ⟨10, 311, 11, false, 297⟩, ⟨11, 34583, 1, false, 297⟩, ⟨12, 16516, 4, true, 1382⟩, ⟨13, 27364, 7, true, 436⟩, ⟨14, 16151, 2, true, 6069⟩, ⟨15, 676, 0, true, 436⟩, ⟨16, 28036, 0, false, 28036⟩, ⟨18, 4372, 4, false, 9⟩, ⟨22, 27652, 14, true, 1382⟩, ⟨26, 4372, 4, false, 9⟩, ⟨30, 17615, 0, false, 17615⟩, ⟨39, 2470, 0, true, 1186⟩, ⟨43, 311, 11, false, 297⟩, ⟨44, 25823, 1, false, 2241⟩, ⟨49, 17350, 14, false, 297⟩])
]

def depthFiveADPBQColumnBlock438 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock438 depthFiveADPBQColumnExceptions438

private theorem depthFiveADPBQColumnBlock438_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 438 depthFiveADMHQColumnBlock438 depthFiveADPBQColumnExceptions438 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock438_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 438 depthFiveADPBQColumnBlock438 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock438_checked depthFiveADPBQColumnBlock438_reuse

def depthFiveADPBQColumnExceptions439 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock439 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock439 depthFiveADPBQColumnExceptions439

private theorem depthFiveADPBQColumnBlock439_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 439 depthFiveADMHQColumnBlock439 depthFiveADPBQColumnExceptions439 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock439_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 439 depthFiveADPBQColumnBlock439 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock439_checked depthFiveADPBQColumnBlock439_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
