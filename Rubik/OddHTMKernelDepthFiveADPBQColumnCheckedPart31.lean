module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart31
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions124 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock124 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock124 depthFiveADPBQColumnExceptions124

private theorem depthFiveADPBQColumnBlock124_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 124 depthFiveADMHQColumnBlock124 depthFiveADPBQColumnExceptions124 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock124_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 124 depthFiveADPBQColumnBlock124 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock124_checked depthFiveADPBQColumnBlock124_reuse

def depthFiveADPBQColumnExceptions125 : ADPBQColumnExceptions := [
  (47, [⟨0, 22902, 6, false, 5263⟩, ⟨1, 8776, 13, false, 5200⟩, ⟨2, 22185, 6, true, 6993⟩, ⟨3, 8047, 9, false, 5263⟩, ⟨5, 13559, 14, true, 6993⟩, ⟨7, 13015, 9, false, 5200⟩, ⟨8, 40001, 7, true, 6993⟩, ⟨10, 39736, 1, false, 5200⟩, ⟨11, 9041, 15, true, 6993⟩, ⟨12, 21847, 5, false, 5200⟩, ⟨13, 8502, 14, false, 5263⟩, ⟨14, 37336, 1, false, 11560⟩, ⟨15, 22447, 1, false, 5263⟩, ⟨18, 22828, 7, false, 5200⟩, ⟨23, 13833, 1, true, 6993⟩, ⟨25, 8047, 9, false, 5263⟩, ⟨30, 37151, 13, true, 6993⟩, ⟨33, 13833, 1, true, 6993⟩, ⟨36, 37151, 13, true, 6993⟩, ⟨38, 13784, 6, false, 5200⟩, ⟨47, 9153, 11, true, 6993⟩, ⟨54, 40079, 0, true, 6993⟩, ⟨62, 8079, 9, true, 6993⟩, ⟨63, 22739, 5, true, 6993⟩, ⟨98, 20513, 2, false, 923⟩, ⟨101, 28600, 14, true, 6229⟩, ⟨103, 19142, 6, false, 3405⟩, ⟨107, 25955, 5, true, 6932⟩, ⟨114, 15303, 11, false, 995⟩, ⟨117, 15831, 11, false, 923⟩, ⟨119, 4808, 15, false, 754⟩]),
  (56, [⟨0, 22917, 15, false, 6993⟩, ⟨1, 8767, 8, false, 5191⟩, ⟨2, 22180, 4, false, 5171⟩, ⟨3, 8056, 1, true, 5200⟩, ⟨4, 37127, 12, false, 6993⟩, ⟨9, 14073, 4, false, 6993⟩, ⟨10, 39727, 1, false, 5191⟩, ⟨12, 21856, 10, false, 6616⟩, ⟨13, 8517, 7, false, 6993⟩, ⟨14, 37327, 8, true, 5200⟩, ⟨15, 22456, 13, true, 5200⟩, ⟨20, 8075, 2, false, 6959⟩, ⟨24, 8767, 8, false, 5191⟩, ⟨25, 8056, 1, true, 5200⟩, ⟨41, 8399, 14, false, 6959⟩, ⟨44, 12989, 2, false, 6948⟩, ⟨45, 39727, 1, false, 5191⟩, ⟨52, 22161, 12, false, 6959⟩, ⟨63, 22743, 10, false, 6959⟩, ⟨68, 9148, 14, false, 6948⟩, ⟨69, 22456, 13, true, 5200⟩, ⟨98, 20497, 12, true, 202⟩, ⟨103, 19147, 13, true, 6416⟩, ⟨107, 25959, 9, true, 7124⟩, ⟨114, 15299, 11, false, 999⟩, ⟨117, 15827, 11, false, 927⟩, ⟨120, 14926, 7, false, 5849⟩])
]

def depthFiveADPBQColumnBlock125 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock125 depthFiveADPBQColumnExceptions125

private theorem depthFiveADPBQColumnBlock125_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 125 depthFiveADMHQColumnBlock125 depthFiveADPBQColumnExceptions125 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock125_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 125 depthFiveADPBQColumnBlock125 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock125_checked depthFiveADPBQColumnBlock125_reuse

def depthFiveADPBQColumnExceptions126 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock126 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock126 depthFiveADPBQColumnExceptions126

private theorem depthFiveADPBQColumnBlock126_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 126 depthFiveADMHQColumnBlock126 depthFiveADPBQColumnExceptions126 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock126_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 126 depthFiveADPBQColumnBlock126 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock126_checked depthFiveADPBQColumnBlock126_reuse

def depthFiveADPBQColumnExceptions127 : ADPBQColumnExceptions := [
  (19, [⟨0, 22883, 8, false, 6959⟩, ⟨1, 8799, 5, false, 6993⟩, ⟨2, 22090, 14, true, 5200⟩, ⟨3, 8147, 9, false, 6959⟩, ⟨4, 37094, 3, false, 6948⟩, ⟨5, 13499, 2, false, 6639⟩, ⟨6, 13707, 5, false, 6948⟩, ⟨7, 13075, 12, true, 5200⟩, ⟨8, 40023, 3, false, 6993⟩, ⟨9, 14127, 3, false, 9059⟩, ⟨10, 39759, 11, false, 9059⟩, ⟨11, 9063, 4, false, 8433⟩, ⟨13, 8483, 2, false, 7047⟩, ⟨14, 37359, 12, false, 6639⟩, ⟨15, 22547, 10, false, 8433⟩, ⟨19, 8799, 5, false, 6993⟩, ⟨29, 13499, 2, false, 6639⟩, ⟨33, 13902, 3, false, 5429⟩, ⟨39, 40197, 7, false, 6881⟩, ⟨47, 9222, 15, false, 5510⟩, ⟨51, 13075, 12, true, 5200⟩, ⟨53, 37293, 2, true, 6635⟩, ⟨70, 40019, 9, false, 6993⟩, ⟨80, 39022, 13, false, 5429⟩, ⟨82, 12107, 14, true, 6635⟩, ⟨89, 23339, 12, true, 6635⟩, ⟨101, 28575, 15, false, 1305⟩])
]

def depthFiveADPBQColumnBlock127 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock127 depthFiveADPBQColumnExceptions127

private theorem depthFiveADPBQColumnBlock127_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 127 depthFiveADMHQColumnBlock127 depthFiveADPBQColumnExceptions127 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock127_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 127 depthFiveADPBQColumnBlock127 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock127_checked depthFiveADPBQColumnBlock127_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
