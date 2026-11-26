module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart11
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions44 : ADPBQColumnExceptions := [
  (12, [⟨1, 4632, 10, false, 810⟩, ⟨2, 25938, 1, false, 810⟩, ⟨4, 30962, 15, true, 290⟩, ⟨5, 17586, 5, true, 1388⟩, ⟨6, 19770, 12, false, 1412⟩, ⟨9, 20114, 8, true, 1388⟩, ⟨10, 30552, 12, false, 68⟩, ⟨11, 4394, 10, false, 68⟩, ⟨12, 26540, 1, true, 1388⟩, ⟨13, 2226, 7, false, 68⟩, ⟨14, 31200, 6, false, 68⟩, ⟨16, 2828, 10, false, 1412⟩, ⟨17, 25266, 14, true, 290⟩]),
  (16, [⟨0, 25200, 1, false, 72⟩, ⟨1, 4628, 10, true, 1388⟩, ⟨2, 25968, 5, false, 68⟩, ⟨3, 2832, 0, false, 2832⟩, ⟨5, 17520, 9, false, 68⟩, ⟨6, 19730, 14, false, 15908⟩, ⟨7, 17970, 12, true, 1388⟩, ⟨8, 30260, 1, false, 68⟩, ⟨10, 30548, 2, true, 1388⟩, ⟨11, 4340, 13, false, 68⟩, ⟨12, 26594, 4, true, 1388⟩, ⟨13, 2160, 6, false, 72⟩, ⟨14, 31266, 6, false, 15908⟩, ⟨15, 25872, 2, false, 2832⟩, ⟨18, 19488, 14, false, 68⟩, ⟨20, 31650, 3, true, 1388⟩, ⟨23, 25868, 11, true, 1388⟩, ⟨28, 25442, 15, false, 68⟩, ⟨30, 2492, 0, true, 1388⟩, ⟨32, 25968, 5, false, 68⟩, ⟨33, 25868, 11, true, 1388⟩, ⟨36, 2492, 0, true, 1388⟩, ⟨41, 31200, 6, false, 68⟩, ⟨44, 30858, 2, false, 68⟩, ⟨49, 2226, 7, false, 68⟩, ⟨52, 4968, 4, false, 68⟩, ⟨53, 2226, 7, false, 68⟩, ⟨55, 2160, 6, false, 72⟩, ⟨59, 20114, 8, true, 1388⟩, ⟨84, 34820, 15, true, 1388⟩, ⟨94, 34628, 7, true, 1388⟩, ⟨98, 32088, 4, false, 754⟩, ⟨114, 33118, 2, true, 6932⟩, ⟨119, 26194, 14, false, 923⟩, ⟨120, 28258, 5, false, 995⟩]),
  (36, [⟨0, 25220, 1, true, 68⟩, ⟨1, 4608, 10, false, 740⟩, ⟨4, 31032, 3, true, 68⟩, ⟨5, 17540, 8, false, 15932⟩, ⟨6, 19746, 14, false, 1388⟩, ⟨7, 17954, 0, false, 17954⟩, ⟨8, 30240, 12, false, 2⟩, ⟨9, 20040, 8, true, 68⟩, ⟨11, 4320, 4, false, 2⟩, ⟨12, 26610, 9, false, 17954⟩, ⟨13, 2180, 13, true, 68⟩, ⟨14, 31250, 6, false, 1388⟩, ⟨15, 25892, 2, false, 1388⟩, ⟨18, 19508, 7, false, 1052⟩, ⟨28, 25458, 14, false, 1032⟩, ⟨30, 2472, 10, false, 1032⟩, ⟨55, 2180, 13, true, 68⟩, ⟨98, 32108, 13, true, 7124⟩, ⟨101, 14619, 8, false, 999⟩, ⟨103, 7536, 14, true, 1422⟩, ⟨107, 4516, 10, true, 202⟩, ⟨114, 33104, 15, true, 7659⟩, ⟨119, 26187, 9, true, 6416⟩, ⟨120, 28251, 8, false, 927⟩])
]

def depthFiveADPBQColumnBlock44 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock44 depthFiveADPBQColumnExceptions44

private theorem depthFiveADPBQColumnBlock44_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 44 depthFiveADMHQColumnBlock44 depthFiveADPBQColumnExceptions44 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock44_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 44 depthFiveADPBQColumnBlock44 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock44_checked depthFiveADPBQColumnBlock44_reuse

def depthFiveADPBQColumnExceptions45 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock45 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock45 depthFiveADPBQColumnExceptions45

private theorem depthFiveADPBQColumnBlock45_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 45 depthFiveADMHQColumnBlock45 depthFiveADPBQColumnExceptions45 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock45_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 45 depthFiveADPBQColumnBlock45 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock45_checked depthFiveADPBQColumnBlock45_reuse

def depthFiveADPBQColumnExceptions46 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock46 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock46 depthFiveADPBQColumnExceptions46

private theorem depthFiveADPBQColumnBlock46_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 46 depthFiveADMHQColumnBlock46 depthFiveADPBQColumnExceptions46 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock46_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 46 depthFiveADPBQColumnBlock46 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock46_checked depthFiveADPBQColumnBlock46_reuse

def depthFiveADPBQColumnExceptions47 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock47 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock47 depthFiveADPBQColumnExceptions47

private theorem depthFiveADPBQColumnBlock47_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 47 depthFiveADMHQColumnBlock47 depthFiveADPBQColumnExceptions47 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock47_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 47 depthFiveADPBQColumnBlock47 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock47_checked depthFiveADPBQColumnBlock47_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
