module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart144
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions576 : ADPBQColumnExceptions := [
  (55, [⟨0, 13922, 6, false, 147⟩, ⟨2, 8966, 9, false, 1127⟩, ⟨3, 36919, 8, false, 5369⟩, ⟨4, 8578, 5, false, 1113⟩, ⟨5, 8718, 13, false, 865⟩, ⟨6, 22385, 7, true, 2009⟩, ⟨7, 39678, 13, true, 2329⟩, ⟨9, 7985, 13, false, 957⟩, ⟨11, 13337, 1, false, 1293⟩, ⟨14, 22978, 14, false, 2589⟩, ⟨17, 13922, 6, false, 147⟩, ⟨66, 22978, 14, false, 2589⟩, ⟨101, 19169, 14, false, 8819⟩])
]

def depthFiveADPBQColumnBlock576 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock576 depthFiveADPBQColumnExceptions576

private theorem depthFiveADPBQColumnBlock576_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 576 depthFiveADMHQColumnBlock576 depthFiveADPBQColumnExceptions576 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock576_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 576 depthFiveADPBQColumnBlock576 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock576_checked depthFiveADPBQColumnBlock576_reuse

def depthFiveADPBQColumnExceptions577 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock577 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock577 depthFiveADPBQColumnExceptions577

private theorem depthFiveADPBQColumnBlock577_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 577 depthFiveADMHQColumnBlock577 depthFiveADPBQColumnExceptions577 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock577_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 577 depthFiveADPBQColumnBlock577 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock577_checked depthFiveADPBQColumnBlock577_reuse

def depthFiveADPBQColumnExceptions578 : ADPBQColumnExceptions := [
  (5, [⟨1, 22304, 8, false, 6053⟩, ⟨2, 8753, 13, false, 3045⟩, ⟨4, 7950, 7, true, 163⟩, ⟨5, 8989, 12, true, 3095⟩, ⟨6, 22952, 8, false, 6454⟩, ⟨7, 39949, 12, true, 1893⟩, ⟨8, 13344, 5, false, 451⟩, ⟨9, 8552, 0, false, 8552⟩, ⟨10, 21726, 5, false, 214⟩, ⟨12, 39713, 13, false, 1869⟩, ⟨14, 22350, 5, false, 173⟩, ⟨15, 36857, 1, false, 5805⟩, ⟨42, 13587, 12, true, 6387⟩, ⟨119, 23777, 13, true, 449⟩])
]

def depthFiveADPBQColumnBlock578 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock578 depthFiveADPBQColumnExceptions578

private theorem depthFiveADPBQColumnBlock578_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 578 depthFiveADMHQColumnBlock578 depthFiveADPBQColumnExceptions578 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock578_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 578 depthFiveADPBQColumnBlock578 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock578_checked depthFiveADPBQColumnBlock578_reuse

def depthFiveADPBQColumnExceptions579 : ADPBQColumnExceptions := [
  (38, [⟨0, 13707, 5, false, 6948⟩, ⟨1, 22090, 14, true, 5200⟩, ⟨2, 8799, 5, false, 6993⟩, ⟨3, 37094, 3, false, 6948⟩, ⟨4, 8147, 9, false, 6959⟩, ⟨5, 9063, 4, false, 8433⟩, ⟨6, 22883, 8, false, 6959⟩, ⟨7, 40023, 3, false, 6993⟩, ⟨8, 13075, 12, true, 5200⟩, ⟨9, 8483, 2, false, 7047⟩, ⟨10, 21947, 12, false, 7047⟩, ⟨12, 39759, 11, false, 9059⟩, ⟨13, 14127, 3, false, 9059⟩, ⟨14, 22547, 10, false, 8433⟩, ⟨15, 37359, 12, false, 6639⟩, ⟨19, 22090, 14, true, 5200⟩, ⟨24, 22090, 14, true, 5200⟩, ⟨29, 9063, 4, false, 8433⟩, ⟨33, 37293, 2, true, 6635⟩, ⟨39, 9222, 15, false, 5510⟩, ⟨41, 22705, 5, false, 5429⟩, ⟨63, 8321, 7, true, 6635⟩, ⟨75, 22083, 4, true, 5200⟩, ⟨82, 39022, 13, false, 5429⟩]),
  (43, [⟨0, 13714, 8, false, 6948⟩, ⟨1, 22083, 4, true, 5200⟩, ⟨2, 8795, 8, false, 6993⟩, ⟨3, 37099, 9, false, 6948⟩, ⟨4, 8151, 3, false, 6959⟩, ⟨5, 9059, 0, false, 9059⟩, ⟨6, 22887, 5, false, 6959⟩, ⟨7, 40019, 9, false, 6993⟩, ⟨8, 13070, 6, true, 5200⟩, ⟨9, 8487, 2, false, 8433⟩, ⟨10, 21951, 10, false, 6639⟩, ⟨11, 13503, 4, false, 7047⟩, ⟨12, 39755, 12, false, 8433⟩, ⟨13, 14123, 4, false, 6639⟩, ⟨14, 22551, 10, false, 7047⟩, ⟨19, 22083, 4, true, 5200⟩, ⟨21, 8795, 8, false, 6993⟩, ⟨33, 37278, 8, false, 5429⟩, ⟨35, 13070, 6, true, 5200⟩, ⟨39, 9237, 15, false, 6881⟩, ⟨43, 21951, 10, false, 6639⟩, ⟨44, 40023, 3, false, 6993⟩, ⟨47, 40182, 7, false, 5510⟩, ⟨49, 13917, 10, true, 6635⟩, ⟨71, 22721, 15, true, 6635⟩, ⟨81, 12111, 6, true, 6635⟩, ⟨83, 12111, 6, true, 6635⟩, ⟨89, 5429, 0, false, 5429⟩]),
  (60, [⟨0, 13768, 6, false, 11560⟩, ⟨1, 22185, 6, true, 6993⟩, ⟨2, 8776, 13, false, 5200⟩, ⟨4, 8047, 9, false, 5263⟩, ⟨5, 9041, 15, true, 6993⟩, ⟨6, 22902, 6, false, 5263⟩, ⟨7, 40001, 7, true, 6993⟩, ⟨8, 13015, 9, false, 5200⟩, ⟨9, 8502, 14, false, 5263⟩, ⟨10, 21847, 5, false, 5200⟩, ⟨11, 13559, 14, true, 6993⟩, ⟨12, 39736, 1, false, 5200⟩, ⟨14, 22447, 1, false, 5263⟩, ⟨20, 37151, 13, true, 6993⟩, ⟨28, 22828, 7, false, 5200⟩, ⟨30, 8079, 9, true, 6993⟩, ⟨33, 37222, 14, false, 5200⟩, ⟨39, 9153, 11, true, 6993⟩, ⟨41, 22739, 5, true, 6993⟩, ⟨44, 40079, 0, true, 6993⟩, ⟨49, 13833, 1, true, 6993⟩, ⟨54, 12997, 12, false, 5200⟩, ⟨85, 23399, 4, true, 6993⟩, ⟨98, 28451, 1, false, 923⟩, ⟨101, 18950, 8, true, 6229⟩, ⟨103, 3405, 0, false, 3405⟩, ⟨114, 40243, 12, false, 3405⟩, ⟨117, 4955, 0, true, 1167⟩, ⟨120, 19335, 8, true, 6932⟩])
]

def depthFiveADPBQColumnBlock579 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock579 depthFiveADPBQColumnExceptions579

private theorem depthFiveADPBQColumnBlock579_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 579 depthFiveADMHQColumnBlock579 depthFiveADPBQColumnExceptions579 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock579_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 579 depthFiveADPBQColumnBlock579 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock579_checked depthFiveADPBQColumnBlock579_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
