module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart2
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions8 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock8 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock8 depthFiveADPBQColumnExceptions8

private theorem depthFiveADPBQColumnBlock8_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 8 depthFiveADMHQColumnBlock8 depthFiveADPBQColumnExceptions8 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock8_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 8 depthFiveADPBQColumnBlock8 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock8_checked depthFiveADPBQColumnBlock8_reuse

def depthFiveADPBQColumnExceptions9 : ADPBQColumnExceptions := [
  (24, [⟨1, 260, 11, false, 68⟩, ⟨2, 27674, 6, true, 1388⟩, ⟨3, 600, 2, false, 72⟩, ⟨4, 35226, 2, false, 15908⟩, ⟨5, 15912, 3, false, 68⟩, ⟨7, 16440, 8, false, 68⟩, ⟨8, 34628, 7, true, 1388⟩, ⟨9, 15908, 0, false, 15908⟩, ⟨10, 34820, 15, true, 1388⟩, ⟨11, 68, 0, false, 68⟩, ⟨12, 28026, 14, true, 1388⟩, ⟨13, 72, 0, false, 72⟩, ⟨14, 34874, 10, false, 15908⟩, ⟨15, 27960, 1, false, 2832⟩, ⟨18, 17372, 13, true, 1388⟩, ⟨20, 30858, 2, false, 68⟩, ⟨23, 26540, 1, true, 1388⟩, ⟨26, 17372, 13, true, 1388⟩, ⟨36, 4968, 4, false, 68⟩, ⟨37, 35226, 2, false, 15908⟩, ⟨38, 26210, 9, true, 1388⟩, ⟨41, 30552, 12, false, 68⟩, ⟨49, 4394, 10, false, 68⟩, ⟨50, 25442, 15, false, 68⟩, ⟨54, 19488, 14, false, 68⟩, ⟨62, 30858, 2, false, 68⟩, ⟨84, 30548, 2, true, 1388⟩, ⟨89, 17520, 9, false, 68⟩, ⟨98, 32846, 9, false, 3405⟩, ⟨103, 6651, 8, false, 923⟩, ⟨114, 32355, 4, false, 923⟩, ⟨115, 3972, 15, false, 388⟩, ⟨117, 32261, 4, false, 995⟩, ⟨118, 17970, 12, true, 1388⟩, ⟨119, 28397, 15, true, 6932⟩, ⟨120, 26122, 1, true, 6229⟩]),
  (44, [⟨0, 27452, 7, false, 1388⟩, ⟨1, 240, 2, false, 2⟩, ⟨3, 620, 11, true, 68⟩, ⟨4, 35210, 4, false, 1388⟩, ⟨5, 15932, 0, false, 15932⟩, ⟨6, 16080, 9, true, 68⟩, ⟨7, 16460, 9, false, 15932⟩, ⟨8, 34608, 4, false, 740⟩, ⟨9, 15888, 5, true, 68⟩, ⟨10, 34800, 12, false, 740⟩, ⟨11, 48, 10, false, 2⟩, ⟨13, 92, 0, true, 68⟩, ⟨14, 34890, 12, false, 1388⟩, ⟨20, 30842, 4, false, 1032⟩, ⟨31, 31634, 4, false, 1052⟩, ⟨33, 26520, 15, false, 1032⟩, ⟨37, 35210, 4, false, 1388⟩, ⟨68, 25848, 2, false, 1032⟩, ⟨98, 32851, 15, true, 9747⟩, ⟨101, 13152, 4, true, 1422⟩, ⟨103, 6658, 5, false, 999⟩, ⟨107, 3050, 10, true, 182⟩, ⟨114, 32362, 3, true, 6416⟩, ⟨117, 32269, 3, true, 1259⟩, ⟨119, 28405, 2, true, 7659⟩, ⟨120, 26115, 4, false, 2747⟩])
]

def depthFiveADPBQColumnBlock9 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock9 depthFiveADPBQColumnExceptions9

private theorem depthFiveADPBQColumnBlock9_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 9 depthFiveADMHQColumnBlock9 depthFiveADPBQColumnExceptions9 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock9_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 9 depthFiveADPBQColumnBlock9 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock9_checked depthFiveADPBQColumnBlock9_reuse

def depthFiveADPBQColumnExceptions10 : ADPBQColumnExceptions := [
  (34, [⟨0, 27362, 6, false, 330⟩, ⟨1, 306, 11, false, 290⟩, ⟨2, 27650, 9, true, 1412⟩, ⟨3, 674, 4, false, 330⟩, ⟨4, 35250, 12, false, 1028⟩, ⟨5, 15842, 8, false, 740⟩, ⟨6, 16146, 14, false, 1028⟩, ⟨7, 16514, 8, true, 1412⟩, ⟨8, 34578, 13, false, 290⟩, ⟨9, 15858, 3, false, 740⟩, ⟨10, 34866, 2, false, 15932⟩, ⟨11, 18, 11, false, 2⟩, ⟨14, 34850, 10, false, 15932⟩, ⟨19, 306, 11, false, 290⟩, ⟨21, 27650, 9, true, 1412⟩, ⟨24, 306, 11, false, 290⟩, ⟨33, 26586, 5, false, 1388⟩, ⟨35, 34578, 13, false, 290⟩, ⟨44, 31580, 1, true, 1412⟩, ⟨119, 28371, 9, true, 6427⟩])
]

def depthFiveADPBQColumnBlock10 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock10 depthFiveADPBQColumnExceptions10

private theorem depthFiveADPBQColumnBlock10_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 10 depthFiveADMHQColumnBlock10 depthFiveADPBQColumnExceptions10 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock10_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 10 depthFiveADPBQColumnBlock10 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock10_checked depthFiveADPBQColumnBlock10_reuse

def depthFiveADPBQColumnExceptions11 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock11 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock11 depthFiveADPBQColumnExceptions11

private theorem depthFiveADPBQColumnBlock11_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 11 depthFiveADMHQColumnBlock11 depthFiveADPBQColumnExceptions11 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock11_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 11 depthFiveADPBQColumnBlock11 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock11_checked depthFiveADPBQColumnBlock11_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
