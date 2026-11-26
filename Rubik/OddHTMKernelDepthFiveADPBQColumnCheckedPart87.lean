module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart87
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions348 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock348 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock348 depthFiveADPBQColumnExceptions348

private theorem depthFiveADPBQColumnBlock348_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 348 depthFiveADMHQColumnBlock348 depthFiveADPBQColumnExceptions348 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock348_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 348 depthFiveADPBQColumnBlock348 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock348_checked depthFiveADPBQColumnBlock348_reuse

def depthFiveADPBQColumnExceptions349 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock349 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock349 depthFiveADPBQColumnExceptions349

private theorem depthFiveADPBQColumnBlock349_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 349 depthFiveADMHQColumnBlock349 depthFiveADPBQColumnExceptions349 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock349_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 349 depthFiveADPBQColumnBlock349 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock349_checked depthFiveADPBQColumnBlock349_reuse

def depthFiveADPBQColumnExceptions350 : ADPBQColumnExceptions := [
  (47, [⟨0, 8502, 14, false, 5263⟩, ⟨1, 39736, 1, false, 5200⟩, ⟨2, 13559, 14, true, 6993⟩, ⟨3, 22447, 1, false, 5263⟩, ⟨5, 22185, 6, true, 6993⟩, ⟨6, 37336, 1, false, 11560⟩, ⟨7, 21847, 5, false, 5200⟩, ⟨8, 9041, 15, true, 6993⟩, ⟨10, 8776, 13, false, 5200⟩, ⟨11, 40001, 7, true, 6993⟩, ⟨12, 13015, 9, false, 5200⟩, ⟨13, 22902, 6, false, 5263⟩, ⟨18, 37222, 14, false, 5200⟩, ⟨20, 13833, 1, true, 6993⟩, ⟨22, 22185, 6, true, 6993⟩, ⟨25, 22447, 1, false, 5263⟩, ⟨26, 37222, 14, false, 5200⟩, ⟨28, 8388, 15, false, 5200⟩, ⟨30, 22739, 5, true, 6993⟩, ⟨33, 8079, 9, true, 6993⟩, ⟨36, 22739, 5, true, 6993⟩, ⟨50, 13188, 2, false, 5200⟩, ⟨54, 21965, 4, false, 5200⟩, ⟨62, 13833, 1, true, 6993⟩, ⟨63, 37151, 13, true, 6993⟩, ⟨84, 39309, 10, true, 6993⟩, ⟨98, 18950, 8, true, 6229⟩, ⟨103, 20580, 6, true, 1093⟩, ⟨107, 40243, 12, false, 3405⟩, ⟨114, 24061, 4, true, 6932⟩, ⟨117, 24472, 4, true, 6229⟩, ⟨119, 13461, 15, false, 923⟩]),
  (56, [⟨0, 8517, 7, false, 6993⟩, ⟨1, 39727, 1, false, 5191⟩, ⟨2, 13548, 12, false, 5171⟩, ⟨3, 22456, 13, true, 5200⟩, ⟨4, 14073, 4, false, 6993⟩, ⟨6, 37327, 8, true, 5200⟩, ⟨7, 21856, 10, false, 6616⟩, ⟨9, 37127, 12, false, 6993⟩, ⟨10, 8767, 8, false, 5191⟩, ⟨11, 39985, 9, false, 9025⟩, ⟨13, 22917, 15, false, 6993⟩, ⟨15, 8056, 1, true, 5200⟩, ⟨16, 22456, 13, true, 5200⟩, ⟨23, 8075, 2, false, 6959⟩, ⟨24, 39727, 1, false, 5191⟩, ⟨26, 37208, 7, false, 6948⟩, ⟨36, 22743, 10, false, 6959⟩, ⟨56, 22161, 12, false, 6959⟩, ⟨68, 12989, 2, false, 6948⟩, ⟨98, 18955, 12, true, 905⟩, ⟨101, 36518, 14, true, 9747⟩, ⟨112, 11900, 11, false, 11564⟩, ⟨114, 24053, 10, false, 5849⟩, ⟨115, 5256, 8, false, 79⟩, ⟨117, 24463, 4, true, 7659⟩, ⟨120, 3390, 6, true, 918⟩])
]

def depthFiveADPBQColumnBlock350 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock350 depthFiveADPBQColumnExceptions350

private theorem depthFiveADPBQColumnBlock350_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 350 depthFiveADMHQColumnBlock350 depthFiveADPBQColumnExceptions350 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock350_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 350 depthFiveADPBQColumnBlock350 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock350_checked depthFiveADPBQColumnBlock350_reuse

def depthFiveADPBQColumnExceptions351 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock351 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock351 depthFiveADPBQColumnExceptions351

private theorem depthFiveADPBQColumnBlock351_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 351 depthFiveADMHQColumnBlock351 depthFiveADPBQColumnExceptions351 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock351_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 351 depthFiveADPBQColumnBlock351 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock351_checked depthFiveADPBQColumnBlock351_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
