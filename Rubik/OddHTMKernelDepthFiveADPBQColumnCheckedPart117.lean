module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart117
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions468 : ADPBQColumnExceptions := [
  (29, [⟨0, 1113, 0, false, 1113⟩, ⟨3, 29981, 4, true, 2009⟩, ⟨4, 15708, 2, false, 147⟩, ⟨6, 32541, 13, false, 5369⟩, ⟨8, 1308, 0, false, 1308⟩, ⟨9, 30379, 12, true, 350⟩, ⟨10, 2740, 10, false, 2283⟩, ⟨13, 26331, 8, false, 957⟩, ⟨14, 17872, 14, true, 6440⟩, ⟨17, 1113, 0, false, 1113⟩, ⟨77, 4727, 10, false, 2589⟩, ⟨101, 1509, 0, false, 1509⟩])
]

def depthFiveADPBQColumnBlock468 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock468 depthFiveADPBQColumnExceptions468

private theorem depthFiveADPBQColumnBlock468_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 468 depthFiveADMHQColumnBlock468 depthFiveADPBQColumnExceptions468 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock468_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 468 depthFiveADPBQColumnBlock468 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock468_checked depthFiveADPBQColumnBlock468_reuse

def depthFiveADPBQColumnExceptions469 : ADPBQColumnExceptions := [
  (59, [⟨0, 957, 0, false, 957⟩, ⟨3, 30075, 4, false, 2589⟩, ⟨4, 15265, 2, true, 350⟩, ⟨6, 32804, 7, true, 6440⟩, ⟨9, 30762, 12, false, 147⟩, ⟨10, 2569, 0, true, 2329⟩, ⟨11, 31123, 3, false, 1127⟩, ⟨13, 26139, 8, false, 1113⟩, ⟨14, 17671, 5, false, 5369⟩, ⟨16, 30075, 4, false, 2589⟩, ⟨61, 30762, 12, false, 147⟩, ⟨120, 36885, 4, false, 8819⟩])
]

def depthFiveADPBQColumnBlock469 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock469 depthFiveADPBQColumnExceptions469

private theorem depthFiveADPBQColumnBlock469_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 469 depthFiveADMHQColumnBlock469 depthFiveADPBQColumnExceptions469 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock469_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 469 depthFiveADPBQColumnBlock469 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock469_checked depthFiveADPBQColumnBlock469_reuse

def depthFiveADPBQColumnExceptions470 : ADPBQColumnExceptions := [
  (40, [⟨1, 32660, 1, false, 1388⟩, ⟨3, 30120, 1, false, 1032⟩, ⟨4, 15788, 11, false, 1052⟩, ⟨5, 25274, 2, false, 1338⟩, ⟨6, 32492, 13, false, 1052⟩, ⟨7, 29568, 14, true, 68⟩, ⟨8, 1388, 0, false, 1388⟩, ⟨10, 2762, 0, false, 2762⟩, ⟨11, 31028, 8, false, 17900⟩, ⟨12, 19680, 12, false, 786⟩, ⟨13, 25992, 8, false, 2762⟩, ⟨14, 17900, 0, false, 17900⟩, ⟨15, 4578, 12, false, 1338⟩, ⟨21, 15432, 12, true, 68⟩, ⟨23, 34578, 13, false, 290⟩, ⟨29, 25274, 2, false, 1338⟩, ⟨33, 34578, 13, false, 290⟩, ⟨39, 674, 4, false, 330⟩, ⟨40, 31028, 8, false, 17900⟩, ⟨49, 16514, 8, true, 1412⟩, ⟨50, 32640, 6, true, 68⟩, ⟨53, 16514, 8, true, 1412⟩, ⟨56, 674, 4, false, 330⟩, ⟨70, 1368, 4, true, 68⟩, ⟨80, 31580, 1, true, 1412⟩, ⟨81, 31580, 1, true, 1412⟩, ⟨82, 19512, 3, false, 290⟩, ⟨83, 31580, 1, true, 1412⟩, ⟨91, 25488, 5, false, 290⟩]),
  (60, [⟨0, 1052, 0, false, 1052⟩, ⟨1, 32640, 6, true, 68⟩, ⟨2, 15452, 11, false, 1388⟩, ⟨3, 30140, 1, false, 1052⟩, ⟨5, 25290, 11, false, 2762⟩, ⟨6, 32472, 13, false, 1032⟩, ⟨7, 29588, 13, false, 1388⟩, ⟨8, 1368, 4, true, 68⟩, ⟨9, 30290, 4, false, 1338⟩, ⟨10, 2778, 10, false, 1338⟩, ⟨11, 31008, 4, false, 786⟩, ⟨12, 19700, 3, false, 17900⟩, ⟨13, 26012, 11, false, 17900⟩, ⟨14, 17880, 3, false, 2762⟩, ⟨21, 15452, 11, false, 1388⟩, ⟨23, 34562, 1, false, 290⟩, ⟨33, 34562, 1, false, 290⟩, ⟨35, 1368, 4, true, 68⟩, ⟨39, 690, 12, false, 330⟩, ⟨40, 31008, 4, false, 786⟩, ⟨42, 31008, 4, false, 786⟩, ⟨45, 2778, 10, false, 1338⟩, ⟨53, 16530, 3, true, 1412⟩, ⟨71, 27666, 5, true, 1412⟩, ⟨80, 31560, 8, false, 290⟩, ⟨82, 19532, 13, true, 1412⟩, ⟨84, 2448, 9, false, 290⟩, ⟨89, 25508, 11, true, 1412⟩])
]

def depthFiveADPBQColumnBlock470 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock470 depthFiveADPBQColumnExceptions470

private theorem depthFiveADPBQColumnBlock470_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 470 depthFiveADMHQColumnBlock470 depthFiveADPBQColumnExceptions470 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock470_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 470 depthFiveADPBQColumnBlock470 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock470_checked depthFiveADPBQColumnBlock470_reuse

def depthFiveADPBQColumnExceptions471 : ADPBQColumnExceptions := [
  (42, [⟨1, 32714, 9, false, 1028⟩, ⟨2, 15428, 11, false, 1028⟩, ⟨4, 15792, 8, false, 330⟩, ⟨5, 25220, 1, true, 68⟩, ⟨6, 32402, 13, false, 330⟩, ⟨7, 29538, 1, false, 330⟩, ⟨8, 1392, 3, false, 330⟩, ⟨9, 30240, 12, false, 2⟩, ⟨10, 2852, 10, false, 1388⟩, ⟨11, 31032, 3, true, 68⟩, ⟨12, 19746, 14, false, 1388⟩, ⟨14, 17954, 0, false, 17954⟩, ⟨15, 4608, 10, false, 740⟩, ⟨18, 962, 6, false, 290⟩, ⟨20, 30194, 4, true, 1412⟩, ⟨24, 32714, 9, false, 1028⟩, ⟨26, 962, 6, false, 290⟩, ⟨28, 32468, 7, true, 1412⟩, ⟨60, 19746, 14, false, 1388⟩, ⟨64, 27452, 7, false, 1388⟩, ⟨97, 33090, 12, true, 1412⟩])
]

def depthFiveADPBQColumnBlock471 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock471 depthFiveADPBQColumnExceptions471

private theorem depthFiveADPBQColumnBlock471_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 471 depthFiveADMHQColumnBlock471 depthFiveADPBQColumnExceptions471 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock471_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 471 depthFiveADPBQColumnBlock471 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock471_checked depthFiveADPBQColumnBlock471_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
