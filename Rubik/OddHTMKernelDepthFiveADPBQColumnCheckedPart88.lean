module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart88
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions352 : ADPBQColumnExceptions := [
  (19, [⟨0, 8483, 2, false, 7047⟩, ⟨1, 39759, 11, false, 9059⟩, ⟨2, 13499, 2, false, 6639⟩, ⟨3, 22547, 10, false, 8433⟩, ⟨4, 14127, 3, false, 9059⟩, ⟨6, 37359, 12, false, 6639⟩, ⟨7, 21947, 12, false, 7047⟩, ⟨8, 9063, 4, false, 8433⟩, ⟨9, 37094, 3, false, 6948⟩, ⟨10, 8799, 5, false, 6993⟩, ⟨11, 40023, 3, false, 6993⟩, ⟨12, 13075, 12, true, 5200⟩, ⟨13, 22883, 8, false, 6959⟩, ⟨14, 13707, 5, false, 6948⟩, ⟨15, 8147, 9, false, 6959⟩, ⟨18, 37293, 2, true, 6635⟩, ⟨20, 13902, 3, false, 5429⟩, ⟨21, 13499, 2, false, 6639⟩, ⟨22, 22090, 14, true, 5200⟩, ⟨24, 39759, 11, false, 9059⟩, ⟨26, 37293, 2, true, 6635⟩, ⟨27, 14127, 3, false, 9059⟩, ⟨38, 8321, 7, true, 6635⟩, ⟨44, 9222, 15, false, 5510⟩, ⟨48, 21947, 12, false, 7047⟩, ⟨87, 39022, 13, false, 5429⟩, ⟨88, 23339, 12, true, 6635⟩, ⟨103, 20556, 11, true, 1348⟩, ⟨105, 12107, 14, true, 6635⟩]),
  (23, [⟨0, 8487, 2, false, 8433⟩, ⟨1, 39755, 12, false, 8433⟩, ⟨2, 13503, 4, false, 7047⟩, ⟨3, 22551, 10, false, 7047⟩, ⟨4, 14123, 4, false, 6639⟩, ⟨5, 22083, 4, true, 5200⟩, ⟨6, 37355, 8, false, 9059⟩, ⟨8, 9059, 0, false, 9059⟩, ⟨9, 37099, 9, false, 6948⟩, ⟨10, 8795, 8, false, 6993⟩, ⟨11, 40019, 9, false, 6993⟩, ⟨12, 13070, 6, true, 5200⟩, ⟨13, 22887, 5, false, 6959⟩, ⟨14, 13714, 8, false, 6948⟩, ⟨15, 8151, 3, false, 6959⟩, ⟨18, 37278, 8, false, 5429⟩, ⟨20, 13917, 10, true, 6635⟩, ⟨22, 22083, 4, true, 5200⟩, ⟨29, 22083, 4, true, 5200⟩, ⟨30, 22721, 15, true, 6635⟩, ⟨35, 9059, 0, false, 9059⟩, ⟨44, 9237, 15, false, 6881⟩, ⟨68, 13075, 12, true, 5200⟩, ⟨92, 5429, 0, false, 5429⟩])
]

def depthFiveADPBQColumnBlock352 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock352 depthFiveADPBQColumnExceptions352

private theorem depthFiveADPBQColumnBlock352_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 352 depthFiveADMHQColumnBlock352 depthFiveADPBQColumnExceptions352 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock352_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 352 depthFiveADPBQColumnBlock352 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock352_checked depthFiveADPBQColumnBlock352_reuse

def depthFiveADPBQColumnExceptions353 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock353 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock353 depthFiveADPBQColumnExceptions353

private theorem depthFiveADPBQColumnBlock353_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 353 depthFiveADMHQColumnBlock353 depthFiveADPBQColumnExceptions353 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock353_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 353 depthFiveADPBQColumnBlock353 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock353_checked depthFiveADPBQColumnBlock353_reuse

def depthFiveADPBQColumnExceptions354 : ADPBQColumnExceptions := [
  (30, [⟨0, 8374, 3, false, 6454⟩, ⟨1, 40097, 1, false, 3045⟩, ⟨2, 13174, 3, false, 6053⟩, ⟨3, 22686, 15, true, 163⟩, ⟨5, 22051, 4, true, 6387⟩, ⟨7, 21984, 9, false, 451⟩, ⟨8, 9173, 4, true, 1893⟩, ⟨9, 37251, 4, true, 885⟩, ⟨10, 9137, 1, false, 1869⟩, ⟨11, 40133, 4, true, 3095⟩, ⟨14, 13817, 13, false, 5805⟩, ⟨15, 8286, 9, false, 173⟩, ⟨114, 24270, 6, true, 1255⟩])
]

def depthFiveADPBQColumnBlock354 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock354 depthFiveADPBQColumnExceptions354

private theorem depthFiveADPBQColumnBlock354_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 354 depthFiveADMHQColumnBlock354 depthFiveADPBQColumnExceptions354 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock354_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 354 depthFiveADPBQColumnBlock354 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock354_checked depthFiveADPBQColumnBlock354_reuse

def depthFiveADPBQColumnExceptions355 : ADPBQColumnExceptions := [
  (54, [⟨0, 8286, 9, false, 173⟩, ⟨1, 40133, 4, true, 3095⟩, ⟨2, 13086, 9, false, 214⟩, ⟨4, 13817, 13, false, 5805⟩, ⟨5, 21984, 9, false, 451⟩, ⟨6, 37251, 4, true, 885⟩, ⟨8, 9137, 1, false, 1869⟩, ⟨10, 9173, 4, true, 1893⟩, ⟨11, 40097, 1, false, 3045⟩, ⟨12, 13174, 3, false, 6053⟩, ⟨13, 22686, 15, true, 163⟩, ⟨15, 8374, 3, false, 6454⟩, ⟨114, 24333, 1, false, 6233⟩])
]

def depthFiveADPBQColumnBlock355 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock355 depthFiveADPBQColumnExceptions355

private theorem depthFiveADPBQColumnBlock355_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 355 depthFiveADMHQColumnBlock355 depthFiveADPBQColumnExceptions355 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock355_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 355 depthFiveADPBQColumnBlock355 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock355_checked depthFiveADPBQColumnBlock355_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
