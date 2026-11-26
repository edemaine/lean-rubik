module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart62
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions248 : ADPBQColumnExceptions := [
  (16, [⟨0, 34890, 12, false, 1388⟩, ⟨1, 15932, 0, false, 15932⟩, ⟨2, 34800, 12, false, 740⟩, ⟨3, 15888, 5, true, 68⟩, ⟨4, 27980, 15, false, 1388⟩, ⟨6, 92, 0, true, 68⟩, ⟨7, 48, 10, false, 2⟩, ⟨8, 28010, 1, false, 17954⟩, ⟨9, 27452, 7, false, 1388⟩, ⟨12, 240, 2, false, 2⟩, ⟨14, 620, 11, true, 68⟩, ⟨15, 16080, 9, true, 68⟩, ⟨20, 17570, 6, false, 1052⟩, ⟨23, 17352, 7, false, 1032⟩, ⟨26, 30572, 2, false, 1052⟩, ⟨28, 4410, 12, false, 1032⟩, ⟨50, 20130, 12, false, 1052⟩, ⟨57, 92, 0, true, 68⟩, ⟨98, 4677, 10, true, 905⟩, ⟨101, 32851, 15, true, 9747⟩, ⟨103, 26115, 4, false, 2747⟩, ⟨107, 7630, 5, true, 1355⟩, ⟨114, 3050, 10, true, 182⟩, ⟨119, 32269, 3, true, 1259⟩, ⟨120, 32508, 7, true, 918⟩]),
  (36, [⟨0, 34874, 10, false, 15908⟩, ⟨1, 15912, 3, false, 68⟩, ⟨2, 34820, 15, true, 1388⟩, ⟨3, 15908, 0, false, 15908⟩, ⟨4, 27960, 1, false, 2832⟩, ⟨5, 34628, 7, true, 1388⟩, ⟨7, 68, 0, false, 68⟩, ⟨8, 28026, 14, true, 1388⟩, ⟨9, 27432, 6, false, 2832⟩, ⟨10, 16440, 8, false, 68⟩, ⟨11, 27674, 6, true, 1388⟩, ⟨12, 260, 11, false, 68⟩, ⟨13, 35226, 2, false, 15908⟩, ⟨14, 600, 2, false, 72⟩, ⟨18, 30552, 12, false, 68⟩, ⟨20, 17586, 5, true, 1388⟩, ⟨26, 30552, 12, false, 68⟩, ⟨28, 4394, 10, false, 68⟩, ⟨30, 26540, 1, true, 1388⟩, ⟨33, 17372, 13, true, 1388⟩, ⟨35, 28026, 14, true, 1388⟩, ⟨38, 4394, 10, false, 68⟩, ⟨41, 4968, 4, false, 68⟩, ⟨54, 25868, 11, true, 1388⟩, ⟨55, 35226, 2, false, 15908⟩, ⟨56, 31650, 3, true, 1388⟩, ⟨62, 17586, 5, true, 1388⟩, ⟨64, 19488, 14, false, 68⟩, ⟨71, 4968, 4, false, 68⟩, ⟨77, 16100, 8, false, 15908⟩, ⟨85, 25968, 5, false, 68⟩, ⟨96, 4628, 10, true, 1388⟩, ⟨98, 4662, 10, true, 1093⟩, ⟨103, 26122, 1, true, 6229⟩, ⟨114, 3066, 5, false, 754⟩, ⟨117, 36138, 3, true, 1093⟩, ⟨119, 32261, 4, false, 995⟩, ⟨120, 32519, 7, true, 1167⟩]),
  (60, [⟨1, 15888, 5, true, 68⟩, ⟨2, 34890, 12, false, 1388⟩, ⟨4, 28010, 1, false, 17954⟩, ⟨6, 48, 10, false, 2⟩, ⟨7, 92, 0, true, 68⟩, ⟨8, 27980, 15, false, 1388⟩, ⟨9, 27408, 9, false, 330⟩, ⟨10, 16490, 8, false, 1028⟩, ⟨11, 27600, 5, false, 330⟩, ⟨12, 330, 0, false, 330⟩, ⟨13, 35180, 1, false, 1028⟩, ⟨14, 650, 11, false, 330⟩, ⟨15, 16170, 3, false, 1028⟩, ⟨19, 15888, 5, true, 68⟩, ⟨23, 17298, 7, false, 290⟩, ⟨32, 34890, 12, false, 1388⟩, ⟨41, 4922, 4, false, 290⟩, ⟨42, 27600, 5, false, 330⟩, ⟨49, 30908, 2, true, 1412⟩, ⟨54, 25892, 2, false, 1388⟩, ⟨83, 17946, 14, true, 1412⟩])
]

def depthFiveADPBQColumnBlock248 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock248 depthFiveADPBQColumnExceptions248

private theorem depthFiveADPBQColumnBlock248_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 248 depthFiveADMHQColumnBlock248 depthFiveADPBQColumnExceptions248 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock248_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 248 depthFiveADPBQColumnBlock248 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock248_checked depthFiveADPBQColumnBlock248_reuse

def depthFiveADPBQColumnExceptions249 : ADPBQColumnExceptions := [
  (20, [⟨0, 34830, 1, false, 9649⟩, ⟨1, 15864, 9, true, 44⟩, ⟨2, 34905, 8, false, 7893⟩, ⟨5, 34676, 7, true, 1376⟩, ⟨6, 24, 0, false, 24⟩, ⟨7, 116, 0, true, 44⟩, ⟨8, 28073, 1, false, 7893⟩, ⟨9, 27384, 5, false, 436⟩, ⟨10, 16476, 12, true, 1376⟩, ⟨11, 27630, 9, false, 345⟩, ⟨12, 345, 0, false, 345⟩, ⟨13, 35273, 1, false, 6069⟩, ⟨14, 636, 2, false, 436⟩, ⟨15, 16185, 8, false, 6069⟩, ⟨22, 34676, 7, true, 1376⟩, ⟨39, 31674, 3, true, 1381⟩, ⟨115, 19974, 14, false, 5228⟩])
]

def depthFiveADPBQColumnBlock249 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock249 depthFiveADPBQColumnExceptions249

private theorem depthFiveADPBQColumnBlock249_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 249 depthFiveADMHQColumnBlock249 depthFiveADPBQColumnExceptions249 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock249_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 249 depthFiveADPBQColumnBlock249 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock249_checked depthFiveADPBQColumnBlock249_reuse

def depthFiveADPBQColumnExceptions250 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock250 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock250 depthFiveADPBQColumnExceptions250

private theorem depthFiveADPBQColumnBlock250_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 250 depthFiveADMHQColumnBlock250 depthFiveADPBQColumnExceptions250 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock250_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 250 depthFiveADPBQColumnBlock250 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock250_checked depthFiveADPBQColumnBlock250_reuse

def depthFiveADPBQColumnExceptions251 : ADPBQColumnExceptions := [
  (16, [⟨0, 35210, 4, false, 1388⟩, ⟨2, 34608, 4, false, 740⟩, ⟨3, 16080, 9, true, 68⟩, ⟨4, 27452, 7, false, 1388⟩, ⟨5, 34800, 12, false, 740⟩, ⟨6, 620, 11, true, 68⟩, ⟨7, 240, 2, false, 2⟩, ⟨9, 27980, 15, false, 1388⟩, ⟨11, 28010, 1, false, 17954⟩, ⟨12, 48, 10, false, 2⟩, ⟨13, 34890, 12, false, 1388⟩, ⟨14, 92, 0, true, 68⟩, ⟨15, 15888, 5, true, 68⟩, ⟨20, 17352, 7, false, 1032⟩, ⟨26, 30842, 4, false, 1032⟩, ⟨28, 4988, 10, false, 1052⟩, ⟨31, 2472, 10, false, 1032⟩, ⟨69, 15888, 5, true, 68⟩, ⟨98, 4516, 10, true, 202⟩, ⟨101, 33104, 15, true, 7659⟩, ⟨103, 26187, 9, true, 6416⟩, ⟨112, 25207, 1, false, 79⟩, ⟨114, 3204, 10, true, 918⟩, ⟨115, 20056, 5, false, 11564⟩, ⟨119, 31745, 7, true, 905⟩, ⟨120, 32944, 6, false, 5849⟩]),
  (36, [⟨0, 35226, 2, false, 15908⟩, ⟨1, 16440, 8, false, 68⟩, ⟨2, 34628, 7, true, 1388⟩, ⟨4, 27432, 6, false, 2832⟩, ⟨5, 34820, 15, true, 1388⟩, ⟨6, 600, 2, false, 72⟩, ⟨7, 260, 11, false, 68⟩, ⟨8, 27674, 6, true, 1388⟩, ⟨9, 27960, 1, false, 2832⟩, ⟨10, 15912, 3, false, 68⟩, ⟨11, 28026, 14, true, 1388⟩, ⟨12, 68, 0, false, 68⟩, ⟨13, 34874, 10, false, 15908⟩, ⟨14, 72, 0, false, 72⟩, ⟨15, 15908, 0, false, 15908⟩, ⟨16, 16100, 8, false, 15908⟩, ⟨18, 30858, 2, false, 68⟩, ⟨23, 17586, 5, true, 1388⟩, ⟨26, 30858, 2, false, 68⟩, ⟨28, 4968, 4, false, 68⟩, ⟨30, 26210, 9, true, 1388⟩, ⟨33, 17586, 5, true, 1388⟩, ⟨34, 35226, 2, false, 15908⟩, ⟨39, 31200, 6, false, 68⟩, ⟨41, 4394, 10, false, 68⟩, ⟨42, 28026, 14, true, 1388⟩, ⟨47, 2226, 7, false, 68⟩, ⟨53, 30552, 12, false, 68⟩, ⟨54, 25442, 15, false, 68⟩, ⟨62, 17372, 13, true, 1388⟩, ⟨71, 4394, 10, false, 68⟩, ⟨90, 4340, 13, false, 68⟩, ⟨98, 4521, 10, false, 3405⟩, ⟨99, 17970, 12, true, 1388⟩, ⟨101, 33118, 2, true, 6932⟩, ⟨114, 3215, 10, true, 1167⟩, ⟨117, 36331, 3, false, 3405⟩])
]

def depthFiveADPBQColumnBlock251 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock251 depthFiveADPBQColumnExceptions251

private theorem depthFiveADPBQColumnBlock251_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 251 depthFiveADMHQColumnBlock251 depthFiveADPBQColumnExceptions251 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock251_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 251 depthFiveADPBQColumnBlock251 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock251_checked depthFiveADPBQColumnBlock251_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
