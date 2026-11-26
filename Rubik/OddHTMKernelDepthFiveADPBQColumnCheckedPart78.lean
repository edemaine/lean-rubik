module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart78
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions312 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock312 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock312 depthFiveADPBQColumnExceptions312

private theorem depthFiveADPBQColumnBlock312_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 312 depthFiveADMHQColumnBlock312 depthFiveADPBQColumnExceptions312 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock312_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 312 depthFiveADPBQColumnBlock312 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock312_checked depthFiveADPBQColumnBlock312_reuse

def depthFiveADPBQColumnExceptions313 : ADPBQColumnExceptions := [
  (8, [⟨0, 31250, 6, false, 1388⟩, ⟨1, 17540, 8, false, 15932⟩, ⟨2, 30528, 2, false, 740⟩, ⟨3, 20040, 8, true, 68⟩, ⟨5, 30240, 12, false, 2⟩, ⟨6, 2180, 13, true, 68⟩, ⟨7, 4320, 4, false, 2⟩, ⟨9, 25220, 1, true, 68⟩, ⟨10, 17954, 0, false, 17954⟩, ⟨11, 25988, 1, false, 15932⟩, ⟨12, 4608, 10, false, 740⟩, ⟨13, 31032, 3, true, 68⟩, ⟨14, 2852, 10, false, 1388⟩, ⟨15, 19746, 14, false, 1388⟩, ⟨20, 20130, 12, false, 1052⟩, ⟨23, 19508, 7, false, 1052⟩, ⟨28, 2210, 6, false, 1032⟩, ⟨55, 31032, 3, true, 68⟩, ⟨69, 19746, 14, false, 1388⟩, ⟨98, 3204, 10, true, 918⟩, ⟨101, 32108, 13, true, 7124⟩, ⟨103, 28251, 8, false, 927⟩, ⟨114, 4516, 10, true, 202⟩, ⟨117, 39797, 8, true, 1355⟩, ⟨120, 31745, 7, true, 905⟩]),
  (28, [⟨0, 31266, 6, false, 15908⟩, ⟨2, 30548, 2, true, 1388⟩, ⟨3, 20060, 9, false, 15908⟩, ⟨4, 25872, 2, false, 2832⟩, ⟨5, 30260, 1, false, 68⟩, ⟨6, 2160, 6, false, 72⟩, ⟨7, 4340, 13, false, 68⟩, ⟨8, 26594, 4, true, 1388⟩, ⟨10, 17970, 12, true, 1388⟩, ⟨11, 25968, 5, false, 68⟩, ⟨12, 4628, 10, true, 1388⟩, ⟨13, 31052, 1, false, 15908⟩, ⟨14, 2832, 0, false, 2832⟩, ⟨15, 19730, 14, false, 15908⟩, ⟨23, 19488, 14, false, 68⟩, ⟨24, 17520, 9, false, 68⟩, ⟨25, 20060, 9, false, 15908⟩, ⟨26, 31200, 6, false, 68⟩, ⟨28, 2226, 7, false, 68⟩, ⟨30, 25868, 11, true, 1388⟩, ⟨31, 4394, 10, false, 68⟩, ⟨33, 19488, 14, false, 68⟩, ⟨36, 25868, 11, true, 1388⟩, ⟨38, 2226, 7, false, 68⟩, ⟨41, 2492, 0, true, 1388⟩, ⟨47, 4968, 4, false, 68⟩, ⟨49, 31650, 3, true, 1388⟩, ⟨53, 31650, 3, true, 1388⟩, ⟨54, 26540, 1, true, 1388⟩, ⟨55, 31052, 1, false, 15908⟩, ⟨56, 30858, 2, false, 68⟩, ⟨59, 25442, 15, false, 68⟩, ⟨63, 25442, 15, false, 68⟩, ⟨64, 17372, 13, true, 1388⟩, ⟨86, 28026, 14, true, 1388⟩, ⟨95, 34628, 7, true, 1388⟩, ⟨96, 260, 11, false, 68⟩, ⟨101, 32088, 4, false, 754⟩, ⟨103, 28258, 5, false, 995⟩, ⟨105, 34820, 15, true, 1388⟩, ⟨107, 6842, 9, true, 1093⟩, ⟨114, 4521, 10, false, 3405⟩, ⟨117, 39805, 3, true, 1167⟩, ⟨119, 32935, 2, true, 6229⟩]),
  (58, [⟨0, 31274, 9, false, 1052⟩, ⟨1, 17610, 3, false, 1388⟩, ⟨2, 30482, 15, true, 68⟩, ⟨3, 20090, 8, false, 1052⟩, ⟨4, 25818, 5, false, 1032⟩, ⟨5, 30290, 4, false, 1338⟩, ⟨7, 4370, 10, true, 68⟩, ⟨8, 26586, 5, false, 1388⟩, ⟨9, 25290, 11, false, 2762⟩, ⟨10, 17880, 3, false, 2762⟩, ⟨11, 26012, 11, false, 17900⟩, ⟨12, 4562, 10, false, 786⟩, ⟨14, 2778, 10, false, 1338⟩, ⟨15, 19700, 3, false, 17900⟩, ⟨17, 31274, 9, false, 1052⟩, ⟨19, 17610, 3, false, 1388⟩, ⟨22, 30290, 4, false, 1338⟩, ⟨23, 19532, 13, true, 1412⟩, ⟨33, 19532, 13, true, 1412⟩, ⟨41, 2448, 9, false, 290⟩, ⟨47, 5012, 10, false, 1028⟩, ⟨51, 4370, 10, true, 68⟩, ⟨52, 30498, 2, true, 68⟩, ⟨59, 25508, 11, true, 1412⟩, ⟨60, 4562, 10, false, 786⟩, ⟨63, 25508, 11, true, 1412⟩, ⟨67, 4562, 10, false, 786⟩, ⟨80, 16530, 3, true, 1412⟩, ⟨82, 34562, 1, false, 290⟩, ⟨84, 27666, 5, true, 1412⟩, ⟨89, 290, 0, false, 290⟩])
]

def depthFiveADPBQColumnBlock313 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock313 depthFiveADPBQColumnExceptions313

private theorem depthFiveADPBQColumnBlock313_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 313 depthFiveADMHQColumnBlock313 depthFiveADPBQColumnExceptions313 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock313_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 313 depthFiveADPBQColumnBlock313 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock313_checked depthFiveADPBQColumnBlock313_reuse

def depthFiveADPBQColumnExceptions314 : ADPBQColumnExceptions := [
  (10, [⟨1, 17594, 9, false, 1388⟩, ⟨2, 30498, 2, true, 68⟩, ⟨4, 25802, 8, false, 1032⟩, ⟨5, 30306, 2, false, 786⟩, ⟨6, 2234, 9, false, 1032⟩, ⟨7, 4386, 7, true, 68⟩, ⟨8, 26570, 8, false, 1388⟩, ⟨10, 17900, 0, false, 17900⟩, ⟨11, 25992, 8, false, 2762⟩, ⟨12, 4578, 12, false, 1338⟩, ⟨13, 31028, 8, false, 17900⟩, ⟨14, 2762, 0, false, 2762⟩, ⟨15, 19680, 12, false, 786⟩, ⟨19, 17594, 9, false, 1388⟩, ⟨23, 19512, 3, false, 290⟩, ⟨24, 17594, 9, false, 1388⟩, ⟨31, 4370, 10, true, 68⟩, ⟨33, 19512, 3, false, 290⟩, ⟨40, 25992, 8, false, 2762⟩, ⟨41, 2468, 0, true, 1412⟩, ⟨47, 4992, 10, false, 330⟩, ⟨51, 4386, 7, true, 68⟩, ⟨80, 16514, 8, true, 1412⟩, ⟨81, 16514, 8, true, 1412⟩, ⟨82, 34578, 13, false, 290⟩, ⟨89, 306, 11, false, 290⟩, ⟨90, 306, 11, false, 290⟩, ⟨91, 306, 11, false, 290⟩]),
  (15, [⟨0, 31295, 6, false, 9537⟩, ⟨1, 17596, 6, false, 12332⟩, ⟨2, 30503, 2, false, 3647⟩, ⟨3, 20111, 3, false, 9537⟩, ⟨4, 25804, 1, false, 2244⟩, ⟨5, 30311, 7, true, 1186⟩, ⟨6, 2236, 0, false, 2236⟩, ⟨7, 4391, 0, true, 2241⟩, ⟨8, 26572, 4, false, 2241⟩, ⟨9, 25276, 2, false, 2064⟩, ⟨10, 17902, 14, true, 1387⟩, ⟨11, 25997, 4, true, 1387⟩, ⟨12, 4583, 10, true, 1186⟩, ⟨13, 31030, 3, false, 6306⟩, ⟨14, 2764, 5, false, 2064⟩, ⟨15, 19685, 9, false, 6306⟩, ⟨18, 31276, 3, false, 12332⟩, ⟨22, 30311, 7, true, 1186⟩, ⟨23, 19517, 13, true, 1186⟩, ⟨25, 20111, 3, false, 9537⟩, ⟨28, 2255, 7, true, 2241⟩, ⟨33, 19517, 13, true, 1186⟩, ⟨35, 26572, 4, false, 2241⟩, ⟨41, 2470, 0, true, 1186⟩, ⟨42, 25997, 4, true, 1387⟩, ⟨43, 17902, 14, true, 1387⟩, ⟨45, 17902, 14, true, 1387⟩, ⟨57, 2236, 0, false, 2236⟩]),
  (34, [⟨1, 17570, 6, false, 1052⟩, ⟨2, 30572, 2, false, 1052⟩, ⟨3, 20130, 12, false, 1052⟩, ⟨4, 25848, 2, false, 1032⟩, ⟨5, 30330, 12, false, 290⟩, ⟨6, 2210, 6, false, 1032⟩, ⟨8, 26520, 15, false, 1032⟩, ⟨9, 25250, 8, false, 1338⟩, ⟨10, 17946, 14, true, 1412⟩, ⟨11, 25922, 15, false, 290⟩, ⟨12, 4652, 10, true, 1412⟩, ⟨13, 30978, 1, false, 786⟩, ⟨14, 2808, 10, false, 2762⟩, ⟨15, 19754, 2, false, 17900⟩, ⟨20, 20040, 8, true, 68⟩, ⟨22, 30330, 12, false, 290⟩, ⟨30, 25892, 2, false, 1388⟩, ⟨36, 25892, 2, false, 1388⟩, ⟨42, 25922, 15, false, 290⟩, ⟨47, 4922, 4, false, 290⟩, ⟨79, 26234, 6, true, 1412⟩, ⟨114, 4450, 5, false, 942⟩])
]

def depthFiveADPBQColumnBlock314 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock314 depthFiveADPBQColumnExceptions314

private theorem depthFiveADPBQColumnBlock314_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 314 depthFiveADMHQColumnBlock314 depthFiveADPBQColumnExceptions314 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock314_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 314 depthFiveADPBQColumnBlock314 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock314_checked depthFiveADPBQColumnBlock314_reuse

def depthFiveADPBQColumnExceptions315 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock315 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock315 depthFiveADPBQColumnExceptions315

private theorem depthFiveADPBQColumnBlock315_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 315 depthFiveADMHQColumnBlock315 depthFiveADPBQColumnExceptions315 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock315_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 315 depthFiveADPBQColumnBlock315 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock315_checked depthFiveADPBQColumnBlock315_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
