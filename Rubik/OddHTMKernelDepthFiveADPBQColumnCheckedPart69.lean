module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart69
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions276 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock276 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock276 depthFiveADPBQColumnExceptions276

private theorem depthFiveADPBQColumnBlock276_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 276 depthFiveADMHQColumnBlock276 depthFiveADPBQColumnExceptions276 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock276_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 276 depthFiveADPBQColumnBlock276 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock276_checked depthFiveADPBQColumnBlock276_reuse

def depthFiveADPBQColumnExceptions277 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock277 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock277 depthFiveADPBQColumnExceptions277

private theorem depthFiveADPBQColumnBlock277_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 277 depthFiveADMHQColumnBlock277 depthFiveADPBQColumnExceptions277 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock277_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 277 depthFiveADPBQColumnBlock277 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock277_checked depthFiveADPBQColumnBlock277_reuse

def depthFiveADPBQColumnExceptions278 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock278 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock278 depthFiveADPBQColumnExceptions278

private theorem depthFiveADPBQColumnBlock278_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 278 depthFiveADMHQColumnBlock278 depthFiveADPBQColumnExceptions278 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock278_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 278 depthFiveADPBQColumnBlock278 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock278_checked depthFiveADPBQColumnBlock278_reuse

def depthFiveADPBQColumnExceptions279 : ADPBQColumnExceptions := [
  (24, [⟨1, 19700, 3, false, 17900⟩, ⟨2, 31008, 4, false, 786⟩, ⟨3, 17880, 3, false, 2762⟩, ⟨4, 26012, 11, false, 17900⟩, ⟨5, 32640, 6, true, 68⟩, ⟨7, 2778, 10, false, 1338⟩, ⟨8, 25290, 11, false, 2762⟩, ⟨10, 15452, 11, false, 1388⟩, ⟨11, 29588, 13, false, 1388⟩, ⟨12, 1368, 4, true, 68⟩, ⟨13, 32472, 13, false, 1032⟩, ⟨14, 1052, 0, false, 1052⟩, ⟨15, 15768, 11, false, 1032⟩, ⟨18, 34562, 1, false, 290⟩, ⟨26, 34562, 1, false, 290⟩, ⟨31, 690, 12, false, 330⟩, ⟨36, 27666, 5, true, 1412⟩, ⟨38, 290, 0, false, 290⟩, ⟨79, 29568, 14, true, 68⟩, ⟨86, 25508, 11, true, 1412⟩, ⟨88, 2448, 9, false, 290⟩, ⟨97, 25508, 11, true, 1412⟩, ⟨101, 34689, 13, false, 5337⟩, ⟨104, 31560, 8, false, 290⟩, ⟨105, 31560, 8, false, 290⟩, ⟨109, 31560, 8, false, 290⟩]),
  (44, [⟨0, 30306, 2, false, 786⟩, ⟨1, 19680, 12, false, 786⟩, ⟨2, 31028, 8, false, 17900⟩, ⟨3, 17900, 0, false, 17900⟩, ⟨4, 25992, 8, false, 2762⟩, ⟨5, 32660, 1, false, 1388⟩, ⟨6, 4578, 12, false, 1338⟩, ⟨7, 2762, 0, false, 2762⟩, ⟨8, 25274, 2, false, 1338⟩, ⟨10, 15432, 12, true, 68⟩, ⟨11, 29568, 14, true, 68⟩, ⟨12, 1388, 0, false, 1388⟩, ⟨14, 1032, 0, false, 1032⟩, ⟨15, 15788, 11, false, 1052⟩, ⟨17, 30306, 2, false, 786⟩, ⟨18, 34578, 13, false, 290⟩, ⟨28, 306, 11, false, 290⟩, ⟨30, 27650, 9, true, 1412⟩, ⟨42, 29568, 14, true, 68⟩, ⟨44, 674, 4, false, 330⟩, ⟨48, 2762, 0, false, 2762⟩, ⟨86, 25488, 5, false, 290⟩, ⟨88, 2468, 0, true, 1412⟩, ⟨97, 25488, 5, false, 290⟩, ⟨105, 31580, 1, true, 1412⟩])
]

def depthFiveADPBQColumnBlock279 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock279 depthFiveADPBQColumnExceptions279

private theorem depthFiveADPBQColumnBlock279_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 279 depthFiveADMHQColumnBlock279 depthFiveADPBQColumnExceptions279 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock279_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 279 depthFiveADPBQColumnBlock279 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock279_checked depthFiveADPBQColumnBlock279_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
