module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart4
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions16 : ADPBQColumnExceptions := [
  (8, [⟨0, 30120, 1, false, 1032⟩, ⟨1, 1388, 0, false, 1388⟩, ⟨2, 29568, 14, true, 68⟩, ⟨3, 1032, 0, false, 1032⟩, ⟨5, 19680, 12, false, 786⟩, ⟨6, 15788, 11, false, 1052⟩, ⟨7, 15432, 12, true, 68⟩, ⟨8, 32660, 1, false, 1388⟩, ⟨10, 31028, 8, false, 17900⟩, ⟨11, 2762, 0, false, 2762⟩, ⟨13, 4578, 12, false, 1338⟩, ⟨15, 25992, 8, false, 2762⟩, ⟨21, 29568, 14, true, 68⟩, ⟨22, 19680, 12, false, 786⟩, ⟨23, 27650, 9, true, 1412⟩, ⟨29, 19680, 12, false, 786⟩, ⟨33, 27650, 9, true, 1412⟩, ⟨39, 16146, 14, false, 1028⟩, ⟨41, 34578, 13, false, 290⟩, ⟨47, 27362, 6, false, 330⟩, ⟨49, 306, 11, false, 290⟩, ⟨52, 1368, 4, true, 68⟩, ⟨60, 25274, 2, false, 1338⟩, ⟨67, 25274, 2, false, 1338⟩, ⟨77, 25992, 8, false, 2762⟩, ⟨81, 2468, 0, true, 1412⟩, ⟨82, 25488, 5, false, 290⟩, ⟨83, 2468, 0, true, 1412⟩, ⟨89, 19512, 3, false, 290⟩, ⟨90, 19512, 3, false, 290⟩]),
  (28, [⟨2, 29588, 13, false, 1388⟩, ⟨3, 1052, 0, false, 1052⟩, ⟨4, 32472, 13, false, 1032⟩, ⟨5, 19700, 3, false, 17900⟩, ⟨7, 15452, 11, false, 1388⟩, ⟨8, 32640, 6, true, 68⟩, ⟨9, 17880, 3, false, 2762⟩, ⟨10, 31008, 4, false, 786⟩, ⟨11, 2778, 10, false, 1338⟩, ⟨12, 25290, 11, false, 2762⟩, ⟨14, 30290, 4, false, 1338⟩, ⟨15, 26012, 11, false, 17900⟩, ⟨21, 29588, 13, false, 1388⟩, ⟨23, 27666, 5, true, 1412⟩, ⟨24, 1368, 4, true, 68⟩, ⟨29, 19700, 3, false, 17900⟩, ⟨33, 27666, 5, true, 1412⟩, ⟨41, 34562, 1, false, 290⟩, ⟨43, 31008, 4, false, 786⟩, ⟨45, 31008, 4, false, 786⟩, ⟨47, 27378, 14, false, 330⟩, ⟨49, 290, 0, false, 290⟩, ⟨63, 16530, 3, true, 1412⟩, ⟨80, 2448, 9, false, 290⟩, ⟨81, 2448, 9, false, 290⟩, ⟨82, 25508, 11, true, 1412⟩, ⟨89, 19532, 13, true, 1412⟩])
]

def depthFiveADPBQColumnBlock16 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock16 depthFiveADPBQColumnExceptions16

private theorem depthFiveADPBQColumnBlock16_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 16 depthFiveADMHQColumnBlock16 depthFiveADPBQColumnExceptions16 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock16_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 16 depthFiveADPBQColumnBlock16 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock16_checked depthFiveADPBQColumnBlock16_reuse

def depthFiveADPBQColumnExceptions17 : ADPBQColumnExceptions := [
  (25, [⟨0, 29981, 4, true, 2009⟩, ⟨1, 1308, 0, false, 1308⟩, ⟨3, 1113, 0, false, 1113⟩, ⟨4, 32541, 13, false, 5369⟩, ⟨6, 15708, 2, false, 147⟩, ⟨7, 15513, 11, false, 1127⟩, ⟨9, 17872, 14, true, 6440⟩, ⟨11, 2740, 10, false, 2283⟩, ⟨14, 30379, 12, true, 350⟩, ⟨15, 26331, 8, false, 957⟩, ⟨16, 1113, 0, false, 1113⟩, ⟨73, 4727, 10, false, 2589⟩, ⟨107, 2265, 10, true, 2231⟩])
]

def depthFiveADPBQColumnBlock17 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock17 depthFiveADPBQColumnExceptions17

private theorem depthFiveADPBQColumnBlock17_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 17 depthFiveADMHQColumnBlock17 depthFiveADPBQColumnExceptions17 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock17_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 17 depthFiveADPBQColumnBlock17 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock17_checked depthFiveADPBQColumnBlock17_reuse

def depthFiveADPBQColumnExceptions18 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock18 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock18 depthFiveADPBQColumnExceptions18

private theorem depthFiveADPBQColumnBlock18_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 18 depthFiveADMHQColumnBlock18 depthFiveADPBQColumnExceptions18 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock18_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 18 depthFiveADPBQColumnBlock18 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock18_checked depthFiveADPBQColumnBlock18_reuse

def depthFiveADPBQColumnExceptions19 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock19 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock19 depthFiveADPBQColumnExceptions19

private theorem depthFiveADPBQColumnBlock19_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 19 depthFiveADMHQColumnBlock19 depthFiveADPBQColumnExceptions19 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock19_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 19 depthFiveADPBQColumnBlock19 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock19_checked depthFiveADPBQColumnBlock19_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
