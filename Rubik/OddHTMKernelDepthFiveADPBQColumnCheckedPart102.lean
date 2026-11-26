module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart102
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions408 : ADPBQColumnExceptions := [
  (27, [⟨0, 4893, 10, true, 2009⟩, ⟨1, 31123, 3, false, 1127⟩, ⟨3, 26139, 8, false, 1113⟩, ⟨4, 17671, 5, false, 5369⟩, ⟨5, 30096, 4, false, 2283⟩, ⟨6, 30762, 12, false, 147⟩, ⟨7, 25658, 8, false, 1308⟩, ⟨9, 32804, 7, true, 6440⟩, ⟨14, 15265, 2, true, 350⟩, ⟨15, 957, 0, false, 957⟩, ⟨16, 26139, 8, false, 1113⟩, ⟨73, 30075, 4, false, 2589⟩, ⟨98, 10019, 9, false, 6875⟩]),
  (48, [⟨0, 4992, 10, false, 330⟩, ⟨1, 31580, 1, true, 1412⟩, ⟨2, 19512, 3, false, 290⟩, ⟨3, 26160, 15, false, 330⟩, ⟨4, 17348, 7, false, 1028⟩, ⟨5, 29834, 12, false, 15932⟩, ⟨6, 30932, 2, false, 1028⟩, ⟨7, 25488, 5, false, 290⟩, ⟨8, 2468, 0, true, 1412⟩, ⟨9, 33066, 4, false, 15932⟩, ⟨10, 740, 0, false, 740⟩, ⟨12, 15120, 3, false, 2⟩, ⟨14, 15140, 11, false, 740⟩, ⟨19, 31580, 1, true, 1412⟩, ⟨21, 19512, 3, false, 290⟩, ⟨31, 27650, 9, true, 1412⟩, ⟨32, 19512, 3, false, 290⟩, ⟨41, 29588, 13, false, 1388⟩, ⟨51, 25488, 5, false, 290⟩, ⟨107, 12874, 14, true, 2127⟩])
]

def depthFiveADPBQColumnBlock408 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock408 depthFiveADPBQColumnExceptions408

private theorem depthFiveADPBQColumnBlock408_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 408 depthFiveADMHQColumnBlock408 depthFiveADPBQColumnExceptions408 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock408_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 408 depthFiveADPBQColumnBlock408 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock408_checked depthFiveADPBQColumnBlock408_reuse

def depthFiveADPBQColumnExceptions409 : ADPBQColumnExceptions := [
  (4, [⟨1, 31560, 8, false, 290⟩, ⟨2, 19532, 13, true, 1412⟩, ⟨3, 26180, 15, false, 1028⟩, ⟨4, 17328, 7, false, 330⟩, ⟨5, 29850, 2, false, 17954⟩, ⟨6, 30912, 2, false, 330⟩, ⟨7, 25508, 11, true, 1412⟩, ⟨8, 2448, 9, false, 290⟩, ⟨9, 33050, 10, false, 17954⟩, ⟨10, 720, 8, false, 2⟩, ⟨11, 33066, 4, false, 15932⟩, ⟨12, 15140, 11, false, 740⟩, ⟨13, 29834, 12, false, 15932⟩, ⟨15, 740, 0, false, 740⟩, ⟨19, 31560, 8, false, 290⟩, ⟨21, 19532, 13, true, 1412⟩, ⟨23, 32660, 1, false, 1388⟩, ⟨24, 31560, 8, false, 290⟩, ⟨31, 27666, 5, true, 1412⟩, ⟨35, 2448, 9, false, 290⟩, ⟨44, 27666, 5, true, 1412⟩]),
  (50, [⟨0, 4988, 10, false, 1052⟩, ⟨1, 31634, 4, false, 1052⟩, ⟨2, 19508, 7, false, 1052⟩, ⟨3, 26226, 14, false, 1052⟩, ⟨4, 17352, 7, false, 1032⟩, ⟨5, 29780, 15, true, 1412⟩, ⟨7, 25458, 14, false, 1032⟩, ⟨8, 2472, 10, false, 1032⟩, ⟨9, 33000, 12, false, 2762⟩, ⟨10, 794, 10, false, 290⟩, ⟨11, 33090, 12, true, 1412⟩, ⟨12, 15186, 14, false, 290⟩, ⟨14, 15194, 9, false, 1338⟩, ⟨15, 786, 0, false, 786⟩, ⟨20, 27452, 7, false, 1388⟩, ⟨22, 29780, 15, true, 1412⟩, ⟨29, 29780, 15, true, 1412⟩, ⟨30, 16080, 9, true, 68⟩, ⟨40, 33090, 12, true, 1412⟩, ⟨56, 962, 6, false, 290⟩, ⟨64, 30194, 4, true, 1412⟩, ⟨69, 786, 0, false, 786⟩])
]

def depthFiveADPBQColumnBlock409 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock409 depthFiveADPBQColumnExceptions409

private theorem depthFiveADPBQColumnBlock409_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 409 depthFiveADMHQColumnBlock409 depthFiveADPBQColumnExceptions409 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock409_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 409 depthFiveADPBQColumnBlock409 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock409_checked depthFiveADPBQColumnBlock409_reuse

def depthFiveADPBQColumnExceptions410 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock410 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock410 depthFiveADPBQColumnExceptions410

private theorem depthFiveADPBQColumnBlock410_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 410 depthFiveADMHQColumnBlock410 depthFiveADPBQColumnExceptions410 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock410_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 410 depthFiveADPBQColumnBlock410 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock410_checked depthFiveADPBQColumnBlock410_reuse

def depthFiveADPBQColumnExceptions411 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock411 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock411 depthFiveADPBQColumnExceptions411

private theorem depthFiveADPBQColumnBlock411_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 411 depthFiveADMHQColumnBlock411 depthFiveADPBQColumnExceptions411 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock411_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 411 depthFiveADPBQColumnBlock411 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock411_checked depthFiveADPBQColumnBlock411_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
