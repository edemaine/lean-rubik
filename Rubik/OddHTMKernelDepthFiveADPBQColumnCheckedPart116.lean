module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart116
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions464 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock464 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock464 depthFiveADPBQColumnExceptions464

private theorem depthFiveADPBQColumnBlock464_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 464 depthFiveADMHQColumnBlock464 depthFiveADPBQColumnExceptions464 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock464_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 464 depthFiveADPBQColumnBlock464 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock464_checked depthFiveADPBQColumnBlock464_reuse

def depthFiveADPBQColumnExceptions465 : ADPBQColumnExceptions := [
  (50, [⟨0, 786, 0, false, 786⟩, ⟨1, 33090, 12, true, 1412⟩, ⟨2, 15186, 14, false, 290⟩, ⟨4, 15194, 9, false, 1338⟩, ⟨6, 33000, 12, false, 2762⟩, ⟨7, 29780, 15, true, 1412⟩, ⟨8, 794, 10, false, 290⟩, ⟨9, 30842, 4, false, 1032⟩, ⟨10, 2472, 10, false, 1032⟩, ⟨11, 31634, 4, false, 1052⟩, ⟨12, 19508, 7, false, 1052⟩, ⟨13, 26226, 14, false, 1052⟩, ⟨14, 17352, 7, false, 1032⟩, ⟨19, 33090, 12, true, 1412⟩, ⟨24, 33090, 12, true, 1412⟩, ⟨31, 30194, 4, true, 1412⟩, ⟨32, 15186, 14, false, 290⟩, ⟨44, 30194, 4, true, 1412⟩, ⟨49, 16080, 9, true, 68⟩, ⟨51, 29780, 15, true, 1412⟩, ⟨70, 962, 6, false, 290⟩])
]

def depthFiveADPBQColumnBlock465 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock465 depthFiveADPBQColumnExceptions465

private theorem depthFiveADPBQColumnBlock465_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 465 depthFiveADMHQColumnBlock465 depthFiveADPBQColumnExceptions465 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock465_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 465 depthFiveADPBQColumnBlock465 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock465_checked depthFiveADPBQColumnBlock465_reuse

def depthFiveADPBQColumnExceptions466 : ADPBQColumnExceptions := [
  (10, [⟨1, 33066, 4, false, 15932⟩, ⟨2, 15140, 11, false, 740⟩, ⟨3, 29834, 12, false, 15932⟩, ⟨5, 25508, 11, true, 1412⟩, ⟨6, 33050, 10, false, 17954⟩, ⟨7, 29850, 2, false, 17954⟩, ⟨8, 720, 8, false, 2⟩, ⟨9, 30912, 2, false, 330⟩, ⟨10, 2448, 9, false, 290⟩, ⟨11, 31560, 8, false, 290⟩, ⟨12, 19532, 13, true, 1412⟩, ⟨13, 26180, 15, false, 1028⟩, ⟨14, 17328, 7, false, 330⟩, ⟨15, 5012, 10, false, 1028⟩, ⟨22, 25508, 11, true, 1412⟩, ⟨28, 32660, 1, false, 1388⟩, ⟨29, 25508, 11, true, 1412⟩, ⟨42, 31560, 8, false, 290⟩, ⟨45, 2448, 9, false, 290⟩, ⟨64, 27666, 5, true, 1412⟩]),
  (26, [⟨0, 720, 8, false, 2⟩, ⟨2, 15120, 3, false, 2⟩, ⟨4, 15140, 11, false, 740⟩, ⟨5, 25488, 5, false, 290⟩, ⟨8, 740, 0, false, 740⟩, ⟨9, 30932, 2, false, 1028⟩, ⟨10, 2468, 0, true, 1412⟩, ⟨11, 31580, 1, true, 1412⟩, ⟨12, 19512, 3, false, 290⟩, ⟨13, 26160, 15, false, 330⟩, ⟨14, 17348, 7, false, 1028⟩, ⟨15, 4992, 10, false, 330⟩, ⟨22, 25488, 5, false, 290⟩, ⟨29, 25488, 5, false, 290⟩, ⟨36, 15452, 11, false, 1388⟩, ⟨40, 31580, 1, true, 1412⟩, ⟨60, 19512, 3, false, 290⟩, ⟨61, 30932, 2, false, 1028⟩, ⟨72, 27650, 9, true, 1412⟩, ⟨103, 34196, 15, false, 7772⟩])
]

def depthFiveADPBQColumnBlock466 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock466 depthFiveADPBQColumnExceptions466

private theorem depthFiveADPBQColumnBlock466_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 466 depthFiveADMHQColumnBlock466 depthFiveADPBQColumnExceptions466 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock466_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 466 depthFiveADPBQColumnBlock466 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock466_checked depthFiveADPBQColumnBlock466_reuse

def depthFiveADPBQColumnExceptions467 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock467 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock467 depthFiveADPBQColumnExceptions467

private theorem depthFiveADPBQColumnBlock467_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 467 depthFiveADMHQColumnBlock467 depthFiveADPBQColumnExceptions467 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock467_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 467 depthFiveADPBQColumnBlock467 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock467_checked depthFiveADPBQColumnBlock467_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
