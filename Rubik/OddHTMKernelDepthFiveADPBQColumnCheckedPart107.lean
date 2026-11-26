module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart107
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions428 : ADPBQColumnExceptions := [
  (16, [⟨0, 650, 11, false, 330⟩, ⟨1, 34652, 13, false, 1028⟩, ⟨3, 27408, 9, false, 330⟩, ⟨4, 16170, 3, false, 1028⟩, ⟨5, 27980, 15, false, 1388⟩, ⟨7, 27600, 5, false, 330⟩, ⟨8, 330, 0, false, 330⟩, ⟨9, 34800, 12, false, 740⟩, ⟨10, 92, 0, true, 68⟩, ⟨11, 34890, 12, false, 1388⟩, ⟨12, 15888, 5, true, 68⟩, ⟨13, 28010, 1, false, 17954⟩, ⟨15, 48, 10, false, 2⟩, ⟨18, 4922, 4, false, 290⟩, ⟨22, 27980, 15, false, 1388⟩, ⟨28, 30908, 2, true, 1412⟩, ⟨35, 330, 0, false, 330⟩, ⟨43, 92, 0, true, 68⟩, ⟨68, 31250, 6, false, 1388⟩, ⟨97, 30330, 12, false, 290⟩]),
  (40, [⟨0, 600, 2, false, 72⟩, ⟨1, 34628, 7, true, 1388⟩, ⟨2, 16440, 8, false, 68⟩, ⟨3, 27432, 6, false, 2832⟩, ⟨5, 28026, 14, true, 1388⟩, ⟨6, 35226, 2, false, 15908⟩, ⟨7, 27674, 6, true, 1388⟩, ⟨8, 260, 11, false, 68⟩, ⟨9, 34874, 10, false, 15908⟩, ⟨10, 68, 0, false, 68⟩, ⟨11, 34820, 15, true, 1388⟩, ⟨12, 15912, 3, false, 68⟩, ⟨13, 27960, 1, false, 2832⟩, ⟨14, 15908, 0, false, 15908⟩, ⟨15, 72, 0, false, 72⟩, ⟨18, 4968, 4, false, 68⟩, ⟨20, 26210, 9, true, 1388⟩, ⟨26, 4968, 4, false, 68⟩, ⟨28, 30858, 2, false, 68⟩, ⟨30, 17372, 13, true, 1388⟩, ⟨33, 30552, 12, false, 68⟩, ⟨35, 260, 11, false, 68⟩, ⟨36, 17372, 13, true, 1388⟩, ⟨41, 26540, 1, true, 1388⟩, ⟨44, 25442, 15, false, 68⟩, ⟨47, 31200, 6, false, 68⟩, ⟨49, 17586, 5, true, 1388⟩, ⟨52, 19488, 14, false, 68⟩, ⟨59, 4394, 10, false, 68⟩, ⟨62, 26210, 9, true, 1388⟩, ⟨71, 26540, 1, true, 1388⟩, ⟨80, 30548, 2, true, 1388⟩, ⟨82, 17520, 9, false, 68⟩, ⟨89, 26594, 4, true, 1388⟩, ⟨94, 4628, 10, true, 1388⟩, ⟨98, 7179, 8, false, 995⟩, ⟨101, 4662, 10, true, 1093⟩, ⟨107, 14719, 15, true, 6229⟩, ⟨114, 7616, 9, true, 1167⟩, ⟨117, 7257, 7, false, 3405⟩]),
  (60, [⟨0, 620, 11, true, 68⟩, ⟨1, 34608, 4, false, 740⟩, ⟨3, 27452, 7, false, 1388⟩, ⟨4, 16080, 9, true, 68⟩, ⟨5, 28010, 1, false, 17954⟩, ⟨6, 35210, 4, false, 1388⟩, ⟨8, 240, 2, false, 2⟩, ⟨9, 34890, 12, false, 1388⟩, ⟨11, 34800, 12, false, 740⟩, ⟨12, 15932, 0, false, 15932⟩, ⟨13, 27980, 15, false, 1388⟩, ⟨14, 15888, 5, true, 68⟩, ⟨15, 92, 0, true, 68⟩, ⟨17, 620, 11, true, 68⟩, ⟨20, 26226, 14, false, 1052⟩, ⟨28, 30842, 4, false, 1032⟩, ⟨76, 35210, 4, false, 1388⟩, ⟨98, 7186, 5, false, 927⟩, ⟨101, 4677, 10, true, 905⟩, ⟨103, 32508, 7, true, 918⟩, ⟨107, 14728, 12, false, 5849⟩, ⟨114, 7630, 5, true, 1355⟩, ⟨117, 7252, 7, true, 202⟩, ⟨119, 36122, 8, false, 747⟩, ⟨120, 39956, 0, true, 7124⟩])
]

def depthFiveADPBQColumnBlock428 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock428 depthFiveADPBQColumnExceptions428

private theorem depthFiveADPBQColumnBlock428_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 428 depthFiveADMHQColumnBlock428 depthFiveADPBQColumnExceptions428 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock428_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 428 depthFiveADPBQColumnBlock428 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock428_checked depthFiveADPBQColumnBlock428_reuse

def depthFiveADPBQColumnExceptions429 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock429 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock429 depthFiveADPBQColumnExceptions429

private theorem depthFiveADPBQColumnBlock429_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 429 depthFiveADMHQColumnBlock429 depthFiveADPBQColumnExceptions429 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock429_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 429 depthFiveADPBQColumnBlock429 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock429_checked depthFiveADPBQColumnBlock429_reuse

def depthFiveADPBQColumnExceptions430 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock430 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock430 depthFiveADPBQColumnExceptions430

private theorem depthFiveADPBQColumnBlock430_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 430 depthFiveADMHQColumnBlock430 depthFiveADPBQColumnExceptions430 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock430_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 430 depthFiveADPBQColumnBlock430 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock430_checked depthFiveADPBQColumnBlock430_reuse

def depthFiveADPBQColumnExceptions431 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock431 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock431 depthFiveADPBQColumnExceptions431

private theorem depthFiveADPBQColumnBlock431_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 431 depthFiveADMHQColumnBlock431 depthFiveADPBQColumnExceptions431 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock431_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 431 depthFiveADPBQColumnBlock431 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock431_checked depthFiveADPBQColumnBlock431_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
