module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart1
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions4 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock4 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock4 depthFiveADPBQColumnExceptions4

private theorem depthFiveADPBQColumnBlock4_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 4 depthFiveADMHQColumnBlock4 depthFiveADPBQColumnExceptions4 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock4_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 4 depthFiveADPBQColumnBlock4 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock4_checked depthFiveADPBQColumnBlock4_reuse

def depthFiveADPBQColumnExceptions5 : ADPBQColumnExceptions := [
  (10, [⟨0, 27600, 5, false, 330⟩, ⟨1, 650, 11, false, 330⟩, ⟨2, 27408, 9, false, 330⟩, ⟨3, 330, 0, false, 330⟩, ⟨4, 34652, 13, false, 1028⟩, ⟨5, 16080, 9, true, 68⟩, ⟨6, 16490, 8, false, 1028⟩, ⟨7, 16170, 3, false, 1028⟩, ⟨9, 16460, 9, false, 15932⟩, ⟨10, 35210, 4, false, 1388⟩, ⟨11, 620, 11, true, 68⟩, ⟨12, 27452, 7, false, 1388⟩, ⟨13, 240, 2, false, 2⟩, ⟨15, 27690, 8, false, 17954⟩, ⟨18, 17946, 14, true, 1412⟩, ⟨20, 30330, 12, false, 290⟩, ⟨34, 27600, 5, false, 330⟩, ⟨45, 35210, 4, false, 1388⟩, ⟨50, 25250, 8, false, 1338⟩, ⟨51, 16170, 3, false, 1028⟩, ⟨109, 17298, 7, false, 290⟩])
]

def depthFiveADPBQColumnBlock5 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock5 depthFiveADPBQColumnExceptions5

private theorem depthFiveADPBQColumnBlock5_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 5 depthFiveADMHQColumnBlock5 depthFiveADPBQColumnExceptions5 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock5_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 5 depthFiveADPBQColumnBlock5 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock5_checked depthFiveADPBQColumnBlock5_reuse

def depthFiveADPBQColumnExceptions6 : ADPBQColumnExceptions := [
  (17, [⟨0, 27745, 5, false, 5440⟩, ⟨1, 582, 0, false, 582⟩, ⟨2, 27487, 5, false, 5623⟩, ⟨3, 401, 0, false, 401⟩, ⟨4, 34696, 1, false, 5344⟩, ⟨5, 16225, 5, true, 5444⟩, ⟨6, 16422, 3, false, 5444⟩, ⟨7, 16241, 3, false, 11925⟩, ⟨10, 35142, 3, true, 5344⟩, ⟨11, 597, 0, true, 401⟩, ⟨12, 27496, 1, true, 5440⟩, ⟨13, 385, 0, false, 385⟩, ⟨14, 34687, 1, false, 5335⟩, ⟨16, 401, 0, false, 401⟩, ⟨117, 31832, 6, true, 1991⟩]),
  (52, [⟨0, 27720, 6, false, 436⟩, ⟨1, 551, 11, false, 345⟩, ⟨2, 27534, 5, false, 345⟩, ⟨3, 436, 0, false, 436⟩, ⟨4, 34769, 12, false, 6069⟩, ⟨5, 16200, 5, true, 44⟩, ⟨6, 16391, 3, false, 6069⟩, ⟨7, 16276, 4, true, 1376⟩, ⟨8, 35060, 15, true, 1376⟩, ⟨10, 35111, 3, false, 7893⟩, ⟨11, 500, 11, true, 44⟩, ⟨12, 27569, 13, false, 7893⟩, ⟨13, 360, 4, false, 24⟩, ⟨20, 30682, 11, true, 1376⟩])
]

def depthFiveADPBQColumnBlock6 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock6 depthFiveADPBQColumnExceptions6

private theorem depthFiveADPBQColumnBlock6_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 6 depthFiveADMHQColumnBlock6 depthFiveADPBQColumnExceptions6 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock6_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 6 depthFiveADPBQColumnBlock6 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock6_checked depthFiveADPBQColumnBlock6_reuse

def depthFiveADPBQColumnExceptions7 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock7 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock7 depthFiveADPBQColumnExceptions7

private theorem depthFiveADPBQColumnBlock7_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 7 depthFiveADMHQColumnBlock7 depthFiveADPBQColumnExceptions7 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock7_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 7 depthFiveADPBQColumnBlock7 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock7_checked depthFiveADPBQColumnBlock7_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
