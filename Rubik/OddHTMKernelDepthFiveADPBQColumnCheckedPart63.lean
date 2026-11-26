module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart63
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions252 : ADPBQColumnExceptions := [
  (2, [⟨1, 16530, 3, true, 1412⟩, ⟨2, 34562, 1, false, 290⟩, ⟨3, 16130, 6, false, 1028⟩, ⟨4, 27378, 14, false, 330⟩, ⟨6, 690, 12, false, 330⟩, ⟨7, 290, 0, false, 290⟩, ⟨8, 27666, 5, true, 1412⟩, ⟨10, 15858, 3, false, 740⟩, ⟨11, 28034, 12, false, 17954⟩, ⟨12, 2, 0, false, 2⟩, ⟨13, 34866, 2, false, 15932⟩, ⟨14, 18, 11, false, 2⟩, ⟨17, 35234, 4, false, 1028⟩, ⟨19, 16530, 3, true, 1412⟩, ⟨23, 17594, 9, false, 1388⟩, ⟨31, 2448, 9, false, 290⟩, ⟨32, 34562, 1, false, 290⟩, ⟨35, 27666, 5, true, 1412⟩, ⟨44, 2448, 9, false, 290⟩, ⟨46, 27666, 5, true, 1412⟩, ⟨70, 25508, 11, true, 1412⟩, ⟨98, 4540, 4, true, 41⟩]),
  (9, [⟨0, 35241, 3, true, 6069⟩, ⟨1, 16524, 12, true, 1382⟩, ⟨2, 34569, 13, false, 297⟩, ⟨3, 16137, 9, true, 6069⟩, ⟨4, 27372, 1, true, 436⟩, ⟨6, 684, 2, true, 436⟩, ⟨7, 297, 0, false, 297⟩, ⟨8, 27660, 6, true, 1382⟩, ⟨9, 28044, 1, false, 28036⟩, ⟨10, 15852, 3, false, 1460⟩, ⟨11, 28041, 4, false, 7415⟩, ⟨12, 9, 0, false, 9⟩, ⟨13, 34860, 4, false, 5900⟩, ⟨14, 12, 1, false, 4⟩, ⟨15, 15849, 5, false, 5900⟩, ⟨17, 35241, 3, true, 6069⟩, ⟨20, 17341, 13, true, 1382⟩, ⟨27, 27372, 1, true, 436⟩, ⟨28, 5000, 0, true, 1382⟩, ⟨30, 26168, 6, false, 297⟩, ⟨31, 2461, 0, true, 1387⟩, ⟨36, 26168, 6, false, 297⟩, ⟨50, 19520, 13, true, 1387⟩, ⟨79, 25809, 2, true, 2241⟩, ⟨87, 17893, 12, true, 1387⟩]),
  (23, [⟨0, 35255, 8, true, 6069⟩, ⟨1, 16516, 4, true, 1382⟩, ⟨2, 34583, 1, false, 297⟩, ⟨3, 16151, 2, true, 6069⟩, ⟨4, 27364, 7, true, 436⟩, ⟨5, 34871, 7, false, 17615⟩, ⟨6, 676, 0, true, 436⟩, ⟨7, 311, 11, false, 297⟩, ⟨8, 27652, 14, true, 1382⟩, ⟨9, 28036, 0, false, 28036⟩, ⟨10, 15844, 5, false, 1460⟩, ⟨11, 28055, 6, false, 7415⟩, ⟨12, 23, 1, false, 9⟩, ⟨13, 34852, 6, false, 5900⟩, ⟨14, 4, 0, false, 4⟩, ⟨15, 15863, 3, false, 5900⟩, ⟨16, 16151, 2, true, 6069⟩, ⟨17, 35255, 8, true, 6069⟩, ⟨19, 16516, 4, true, 1382⟩, ⟨25, 16151, 2, true, 6069⟩, ⟨26, 30934, 11, true, 1382⟩, ⟨28, 4997, 4, false, 297⟩, ⟨30, 26165, 1, true, 1382⟩, ⟨38, 4997, 4, false, 297⟩, ⟨68, 2255, 7, true, 2241⟩, ⟨71, 4372, 4, false, 9⟩, ⟨72, 20092, 5, false, 3647⟩, ⟨94, 17902, 14, true, 1387⟩]),
  (42, [⟨1, 16490, 8, false, 1028⟩, ⟨2, 34652, 13, false, 1028⟩, ⟨3, 16170, 3, false, 1028⟩, ⟨4, 27408, 9, false, 330⟩, ⟨5, 34890, 12, false, 1388⟩, ⟨6, 650, 11, false, 330⟩, ⟨7, 330, 0, false, 330⟩, ⟨8, 27600, 5, false, 330⟩, ⟨9, 28010, 1, false, 17954⟩, ⟨10, 15888, 5, true, 68⟩, ⟨11, 27980, 15, false, 1388⟩, ⟨12, 92, 0, true, 68⟩, ⟨14, 48, 10, false, 2⟩, ⟨20, 17298, 7, false, 290⟩, ⟨22, 34890, 12, false, 1388⟩, ⟨26, 30908, 2, true, 1412⟩, ⟨35, 27600, 5, false, 330⟩, ⟨36, 26234, 6, true, 1412⟩, ⟨43, 15888, 5, true, 68⟩, ⟨52, 31626, 10, false, 17900⟩, ⟨94, 17946, 14, true, 1412⟩])
]

def depthFiveADPBQColumnBlock252 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock252 depthFiveADPBQColumnExceptions252

private theorem depthFiveADPBQColumnBlock252_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 252 depthFiveADMHQColumnBlock252 depthFiveADPBQColumnExceptions252 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock252_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 252 depthFiveADPBQColumnBlock252 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock252_checked depthFiveADPBQColumnBlock252_reuse

def depthFiveADPBQColumnExceptions253 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock253 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock253 depthFiveADPBQColumnExceptions253

private theorem depthFiveADPBQColumnBlock253_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 253 depthFiveADMHQColumnBlock253 depthFiveADPBQColumnExceptions253 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock253_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 253 depthFiveADPBQColumnBlock253 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock253_checked depthFiveADPBQColumnBlock253_reuse

def depthFiveADPBQColumnExceptions254 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock254 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock254 depthFiveADPBQColumnExceptions254

private theorem depthFiveADPBQColumnBlock254_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 254 depthFiveADMHQColumnBlock254 depthFiveADPBQColumnExceptions254 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock254_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 254 depthFiveADPBQColumnBlock254 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock254_checked depthFiveADPBQColumnBlock254_reuse

def depthFiveADPBQColumnExceptions255 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock255 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock255 depthFiveADPBQColumnExceptions255

private theorem depthFiveADPBQColumnBlock255_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 255 depthFiveADMHQColumnBlock255 depthFiveADPBQColumnExceptions255 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock255_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 255 depthFiveADPBQColumnBlock255 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock255_checked depthFiveADPBQColumnBlock255_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
