module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart55
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions220 : ADPBQColumnExceptions := [
  (36, [⟨0, 37348, 5, false, 2080⟩, ⟨1, 13511, 3, false, 6203⟩, ⟨2, 39748, 14, true, 1195⟩, ⟨3, 14116, 4, false, 2080⟩, ⟨4, 22559, 9, false, 6303⟩, ⟨5, 40012, 5, false, 2999⟩, ⟨6, 8495, 3, false, 6303⟩, ⟨7, 9052, 4, true, 1195⟩, ⟨8, 21959, 9, false, 6203⟩, ⟨10, 13063, 3, false, 7396⟩, ⟨11, 22100, 4, true, 8788⟩, ⟨12, 8788, 0, false, 8788⟩, ⟨13, 37080, 4, false, 3628⟩, ⟨14, 8159, 2, false, 8145⟩, ⟨15, 13720, 3, false, 12328⟩, ⟨18, 8322, 5, true, 1195⟩, ⟨22, 40012, 5, false, 2999⟩, ⟨24, 13511, 3, false, 6203⟩, ⟨27, 22559, 9, false, 6303⟩, ⟨32, 39748, 14, true, 1195⟩, ⟨35, 21959, 9, false, 6203⟩, ⟨44, 22019, 4, true, 6357⟩, ⟨50, 40191, 14, true, 6357⟩, ⟨62, 22715, 10, false, 6203⟩, ⟨64, 40031, 3, false, 7401⟩, ⟨101, 20466, 2, true, 782⟩]),
  (43, [⟨0, 37355, 8, false, 9059⟩, ⟨1, 13503, 4, false, 7047⟩, ⟨2, 39755, 12, false, 8433⟩, ⟨3, 14123, 4, false, 6639⟩, ⟨4, 22551, 10, false, 7047⟩, ⟨5, 40019, 9, false, 6993⟩, ⟨6, 8487, 2, false, 8433⟩, ⟨7, 9059, 0, false, 9059⟩, ⟨8, 21951, 10, false, 6639⟩, ⟨9, 22887, 5, false, 6959⟩, ⟨10, 13070, 6, true, 5200⟩, ⟨11, 22083, 4, true, 5200⟩, ⟨12, 8795, 8, false, 6993⟩, ⟨13, 37099, 9, false, 6948⟩, ⟨15, 13714, 8, false, 6948⟩, ⟨17, 37355, 8, false, 9059⟩, ⟨19, 13503, 4, false, 7047⟩, ⟨20, 22721, 15, true, 6635⟩, ⟨28, 37278, 8, false, 5429⟩, ⟨29, 40019, 9, false, 6993⟩, ⟨31, 22025, 10, false, 6881⟩, ⟨32, 39755, 12, false, 8433⟩, ⟨36, 13917, 10, true, 6635⟩, ⟨64, 40023, 3, false, 6993⟩, ⟨86, 12111, 6, true, 6635⟩, ⟨88, 39008, 1, false, 5429⟩, ⟨92, 12111, 6, true, 6635⟩, ⟨120, 20867, 2, false, 1305⟩]),
  (47, [⟨0, 37359, 12, false, 6639⟩, ⟨2, 39759, 11, false, 9059⟩, ⟨3, 14127, 3, false, 9059⟩, ⟨4, 22547, 10, false, 8433⟩, ⟨5, 40023, 3, false, 6993⟩, ⟨6, 8483, 2, false, 7047⟩, ⟨7, 9063, 4, false, 8433⟩, ⟨8, 21947, 12, false, 7047⟩, ⟨9, 22883, 8, false, 6959⟩, ⟨10, 13075, 12, true, 5200⟩, ⟨11, 22090, 14, true, 5200⟩, ⟨12, 8799, 5, false, 6993⟩, ⟨13, 37094, 3, false, 6948⟩, ⟨14, 8147, 9, false, 6959⟩, ⟨18, 8321, 7, true, 6635⟩, ⟨30, 13902, 3, false, 5429⟩, ⟨31, 22009, 10, false, 5510⟩, ⟨38, 37293, 2, true, 6635⟩, ⟨40, 22090, 14, true, 5200⟩, ⟨42, 22090, 14, true, 5200⟩, ⟨47, 22083, 4, true, 5200⟩, ⟨48, 9063, 4, false, 8433⟩, ⟨105, 5437, 11, false, 5429⟩])
]

def depthFiveADPBQColumnBlock220 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock220 depthFiveADPBQColumnExceptions220

private theorem depthFiveADPBQColumnBlock220_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 220 depthFiveADMHQColumnBlock220 depthFiveADPBQColumnExceptions220 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock220_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 220 depthFiveADPBQColumnBlock220 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock220_checked depthFiveADPBQColumnBlock220_reuse

def depthFiveADPBQColumnExceptions221 : ADPBQColumnExceptions := [
  (22, [⟨0, 37052, 10, true, 6440⟩, ⟨3, 14166, 15, true, 350⟩, ⟨6, 7985, 13, false, 957⟩, ⟨8, 22248, 14, false, 2283⟩, ⟨9, 22385, 7, true, 2009⟩, ⟨10, 13578, 5, false, 1308⟩, ⟨12, 8966, 9, false, 1127⟩, ⟨13, 36919, 8, false, 5369⟩, ⟨14, 8578, 5, false, 1113⟩, ⟨15, 13922, 6, false, 147⟩, ⟨27, 22978, 14, false, 2589⟩, ⟨66, 8578, 5, false, 1113⟩, ⟨103, 14583, 3, false, 6875⟩])
]

def depthFiveADPBQColumnBlock221 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock221 depthFiveADPBQColumnExceptions221

private theorem depthFiveADPBQColumnBlock221_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 221 depthFiveADMHQColumnBlock221 depthFiveADPBQColumnExceptions221 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock221_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 221 depthFiveADPBQColumnBlock221 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock221_checked depthFiveADPBQColumnBlock221_reuse

def depthFiveADPBQColumnExceptions222 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock222 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock222 depthFiveADPBQColumnExceptions222

private theorem depthFiveADPBQColumnBlock222_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 222 depthFiveADMHQColumnBlock222 depthFiveADPBQColumnExceptions222 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock222_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 222 depthFiveADPBQColumnBlock222 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock222_checked depthFiveADPBQColumnBlock222_reuse

def depthFiveADPBQColumnExceptions223 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock223 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock223 depthFiveADPBQColumnExceptions223

private theorem depthFiveADPBQColumnBlock223_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 223 depthFiveADMHQColumnBlock223 depthFiveADPBQColumnExceptions223 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock223_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 223 depthFiveADPBQColumnBlock223 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock223_checked depthFiveADPBQColumnBlock223_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
