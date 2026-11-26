module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart126
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions504 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock504 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock504 depthFiveADPBQColumnExceptions504

private theorem depthFiveADPBQColumnBlock504_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 504 depthFiveADMHQColumnBlock504 depthFiveADPBQColumnExceptions504 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock504_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 504 depthFiveADPBQColumnBlock504 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock504_checked depthFiveADPBQColumnBlock504_reuse

def depthFiveADPBQColumnExceptions505 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock505 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock505 depthFiveADPBQColumnExceptions505

private theorem depthFiveADPBQColumnBlock505_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 505 depthFiveADMHQColumnBlock505 depthFiveADPBQColumnExceptions505 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock505_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 505 depthFiveADPBQColumnBlock505 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock505_checked depthFiveADPBQColumnBlock505_reuse

def depthFiveADPBQColumnExceptions506 : ADPBQColumnExceptions := [
  (18, [⟨0, 15792, 8, false, 330⟩, ⟨1, 29538, 1, false, 330⟩, ⟨2, 1392, 3, false, 330⟩, ⟨3, 32402, 13, false, 330⟩, ⟨5, 2852, 10, false, 1388⟩, ⟨6, 30186, 5, false, 1028⟩, ⟨8, 15428, 11, false, 1028⟩, ⟨9, 4608, 10, false, 740⟩, ⟨10, 25220, 1, true, 68⟩, ⟨11, 19746, 14, false, 1388⟩, ⟨12, 31032, 3, true, 68⟩, ⟨13, 17954, 0, false, 17954⟩, ⟨14, 25988, 1, false, 15932⟩, ⟨15, 30240, 12, false, 2⟩, ⟨20, 962, 6, false, 290⟩, ⟨22, 2852, 10, false, 1388⟩, ⟨25, 32402, 13, false, 330⟩, ⟨28, 15738, 2, false, 290⟩, ⟨35, 15428, 11, false, 1028⟩, ⟨58, 29592, 4, false, 2762⟩, ⟨92, 15186, 14, false, 290⟩])
]

def depthFiveADPBQColumnBlock506 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock506 depthFiveADPBQColumnExceptions506

private theorem depthFiveADPBQColumnBlock506_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 506 depthFiveADMHQColumnBlock506 depthFiveADPBQColumnExceptions506 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock506_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 506 depthFiveADPBQColumnBlock506 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock506_checked depthFiveADPBQColumnBlock506_reuse

def depthFiveADPBQColumnExceptions507 : ADPBQColumnExceptions := [
  (20, [⟨0, 15738, 2, false, 290⟩, ⟨1, 29592, 4, false, 2762⟩, ⟨3, 32468, 7, true, 1412⟩, ⟨4, 962, 6, false, 290⟩, ⟨5, 2808, 10, false, 2762⟩, ⟨6, 30194, 4, true, 1412⟩, ⟨7, 32706, 12, false, 17900⟩, ⟨9, 4652, 10, true, 1412⟩, ⟨11, 19754, 2, false, 17900⟩, ⟨13, 17946, 14, true, 1412⟩, ⟨14, 25922, 15, false, 290⟩, ⟨15, 30330, 12, false, 290⟩, ⟨28, 15792, 8, false, 330⟩, ⟨31, 15428, 11, false, 1028⟩, ⟨38, 15792, 8, false, 330⟩, ⟨114, 12644, 6, false, 6814⟩, ⟨117, 27393, 13, false, 2121⟩]),
  (24, [⟨0, 15768, 11, false, 1032⟩, ⟨1, 29588, 13, false, 1388⟩, ⟨2, 1368, 4, true, 68⟩, ⟨5, 2778, 10, false, 1338⟩, ⟨7, 32640, 6, true, 68⟩, ⟨8, 15452, 11, false, 1388⟩, ⟨10, 25290, 11, false, 2762⟩, ⟨11, 19700, 3, false, 17900⟩, ⟨12, 31008, 4, false, 786⟩, ⟨13, 17880, 3, false, 2762⟩, ⟨14, 26012, 11, false, 17900⟩, ⟨15, 30290, 4, false, 1338⟩, ⟨21, 1368, 4, true, 68⟩, ⟨23, 290, 0, false, 290⟩, ⟨33, 290, 0, false, 290⟩, ⟨39, 27378, 14, false, 330⟩, ⟨41, 16530, 3, true, 1412⟩, ⟨45, 25290, 11, false, 2762⟩, ⟨58, 29568, 14, true, 68⟩, ⟨63, 34562, 1, false, 290⟩, ⟨80, 25508, 11, true, 1412⟩, ⟨81, 25508, 11, true, 1412⟩, ⟨82, 2448, 9, false, 290⟩, ⟨90, 31560, 8, false, 290⟩, ⟨91, 31560, 8, false, 290⟩, ⟨98, 12195, 4, true, 1431⟩]),
  (44, [⟨1, 29568, 14, true, 68⟩, ⟨2, 1388, 0, false, 1388⟩, ⟨5, 2762, 0, false, 2762⟩, ⟨7, 32660, 1, false, 1388⟩, ⟨8, 15432, 12, true, 68⟩, ⟨9, 4578, 12, false, 1338⟩, ⟨10, 25274, 2, false, 1338⟩, ⟨11, 19680, 12, false, 786⟩, ⟨12, 31028, 8, false, 17900⟩, ⟨13, 17900, 0, false, 17900⟩, ⟨14, 25992, 8, false, 2762⟩, ⟨23, 306, 11, false, 290⟩, ⟨24, 29568, 14, true, 68⟩, ⟨29, 2762, 0, false, 2762⟩, ⟨31, 15452, 11, false, 1388⟩, ⟨32, 1388, 0, false, 1388⟩, ⟨33, 306, 11, false, 290⟩, ⟨41, 16514, 8, true, 1412⟩, ⟨44, 15452, 11, false, 1388⟩, ⟨48, 32660, 1, false, 1388⟩, ⟨61, 4578, 12, false, 1338⟩, ⟨80, 25488, 5, false, 290⟩, ⟨81, 25488, 5, false, 290⟩, ⟨82, 2468, 0, true, 1412⟩, ⟨91, 31580, 1, true, 1412⟩])
]

def depthFiveADPBQColumnBlock507 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock507 depthFiveADPBQColumnExceptions507

private theorem depthFiveADPBQColumnBlock507_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 507 depthFiveADMHQColumnBlock507 depthFiveADPBQColumnExceptions507 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock507_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 507 depthFiveADPBQColumnBlock507 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock507_checked depthFiveADPBQColumnBlock507_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
