module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart54
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions216 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock216 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock216 depthFiveADPBQColumnExceptions216

private theorem depthFiveADPBQColumnBlock216_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 216 depthFiveADMHQColumnBlock216 depthFiveADPBQColumnExceptions216 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock216_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 216 depthFiveADPBQColumnBlock216 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock216_checked depthFiveADPBQColumnBlock216_reuse

def depthFiveADPBQColumnExceptions217 : ADPBQColumnExceptions := [
  (34, [⟨0, 36919, 8, false, 5369⟩, ⟨2, 39678, 13, true, 2329⟩, ⟨3, 13922, 6, false, 147⟩, ⟨4, 22385, 7, true, 2009⟩, ⟨6, 8578, 5, false, 1113⟩, ⟨7, 8966, 9, false, 1127⟩, ⟨12, 8718, 13, false, 865⟩, ⟨13, 37052, 10, true, 6440⟩, ⟨14, 7985, 13, false, 957⟩, ⟨16, 13922, 6, false, 147⟩, ⟨61, 22978, 14, false, 2589⟩])
]

def depthFiveADPBQColumnBlock217 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock217 depthFiveADPBQColumnExceptions217

private theorem depthFiveADPBQColumnBlock217_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 217 depthFiveADMHQColumnBlock217 depthFiveADPBQColumnExceptions217 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock217_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 217 depthFiveADPBQColumnBlock217 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock217_checked depthFiveADPBQColumnBlock217_reuse

def depthFiveADPBQColumnExceptions218 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock218 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock218 depthFiveADPBQColumnExceptions218

private theorem depthFiveADPBQColumnBlock218_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 218 depthFiveADMHQColumnBlock218 depthFiveADPBQColumnExceptions218 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock218_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 218 depthFiveADPBQColumnBlock218 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock218_checked depthFiveADPBQColumnBlock218_reuse

def depthFiveADPBQColumnExceptions219 : ADPBQColumnExceptions := [
  (19, [⟨0, 36857, 1, false, 5805⟩, ⟨2, 39713, 13, false, 1869⟩, ⟨3, 14035, 12, true, 885⟩, ⟨4, 22350, 5, false, 173⟩, ⟨5, 39949, 12, true, 1893⟩, ⟨7, 8989, 12, true, 3095⟩, ⟨8, 21726, 5, false, 214⟩, ⟨9, 22952, 8, false, 6454⟩, ⟨10, 13344, 5, false, 451⟩, ⟨11, 22304, 8, false, 6053⟩, ⟨12, 8753, 13, false, 3045⟩, ⟨13, 36997, 12, true, 1149⟩, ⟨24, 13587, 12, true, 6387⟩]),
  (52, [⟨1, 13559, 14, true, 6993⟩, ⟨2, 39736, 1, false, 5200⟩, ⟨3, 14068, 0, false, 14068⟩, ⟨4, 22447, 1, false, 5263⟩, ⟨5, 40001, 7, true, 6993⟩, ⟨7, 9041, 15, true, 6993⟩, ⟨8, 21847, 5, false, 5200⟩, ⟨9, 22902, 6, false, 5263⟩, ⟨10, 13015, 9, false, 5200⟩, ⟨11, 22185, 6, true, 6993⟩, ⟨12, 8776, 13, false, 5200⟩, ⟨14, 8047, 9, false, 5263⟩, ⟨15, 13768, 6, false, 11560⟩, ⟨20, 22739, 5, true, 6993⟩, ⟨22, 40001, 7, true, 6993⟩, ⟨26, 8388, 15, false, 5200⟩, ⟨28, 37222, 14, false, 5200⟩, ⟨30, 13833, 1, true, 6993⟩, ⟨31, 21965, 4, false, 5200⟩, ⟨33, 22828, 7, false, 5200⟩, ⟨38, 37222, 14, false, 5200⟩, ⟨39, 12997, 12, false, 5200⟩, ⟨41, 37151, 13, true, 6993⟩, ⟨47, 22156, 10, false, 5200⟩, ⟨49, 8079, 9, true, 6993⟩, ⟨54, 9153, 11, true, 6993⟩, ⟨71, 37151, 13, true, 6993⟩, ⟨81, 23577, 12, true, 6993⟩, ⟨88, 39045, 2, true, 6993⟩, ⟨98, 36019, 1, false, 754⟩, ⟨101, 20513, 2, false, 923⟩, ⟨108, 12007, 8, false, 5200⟩, ⟨114, 25955, 5, true, 6932⟩, ⟨117, 13363, 5, true, 6229⟩, ⟨119, 15831, 11, false, 923⟩]),
  (57, [⟨1, 13548, 12, false, 5171⟩, ⟨2, 39727, 1, false, 5191⟩, ⟨3, 14073, 4, false, 6993⟩, ⟨4, 22456, 13, true, 5200⟩, ⟨5, 39985, 9, false, 9025⟩, ⟨6, 8517, 7, false, 6993⟩, ⟨9, 22917, 15, false, 6993⟩, ⟨11, 22180, 4, false, 5171⟩, ⟨12, 8767, 8, false, 5191⟩, ⟨13, 37127, 12, false, 6993⟩, ⟨14, 8056, 1, true, 5200⟩, ⟨15, 13759, 3, true, 5200⟩, ⟨16, 14073, 4, false, 6993⟩, ⟨17, 37327, 8, true, 5200⟩, ⟨33, 22833, 6, false, 6959⟩, ⟨50, 40163, 7, false, 6959⟩, ⟨56, 12989, 2, false, 6948⟩, ⟨60, 8767, 8, false, 5191⟩, ⟨66, 8056, 1, true, 5200⟩, ⟨98, 36014, 1, false, 747⟩, ⟨103, 14926, 7, false, 5849⟩, ⟨107, 23857, 12, true, 918⟩, ⟨112, 9628, 14, false, 1189⟩, ⟨114, 25959, 9, true, 7124⟩, ⟨117, 13358, 6, true, 905⟩, ⟨119, 15827, 11, false, 927⟩])
]

def depthFiveADPBQColumnBlock219 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock219 depthFiveADPBQColumnExceptions219

private theorem depthFiveADPBQColumnBlock219_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 219 depthFiveADMHQColumnBlock219 depthFiveADPBQColumnExceptions219 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock219_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 219 depthFiveADPBQColumnBlock219 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock219_checked depthFiveADPBQColumnBlock219_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
