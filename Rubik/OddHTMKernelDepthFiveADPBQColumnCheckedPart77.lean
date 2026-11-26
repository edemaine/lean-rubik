module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart77
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions308 : ADPBQColumnExceptions := [
  (18, [⟨1, 17970, 12, true, 1388⟩, ⟨2, 30260, 1, false, 68⟩, ⟨3, 19730, 14, false, 15908⟩, ⟨5, 30548, 2, true, 1388⟩, ⟨6, 2832, 0, false, 2832⟩, ⟨7, 4628, 10, true, 1388⟩, ⟨8, 25968, 5, false, 68⟩, ⟨9, 25872, 2, false, 2832⟩, ⟨10, 17520, 9, false, 68⟩, ⟨11, 26594, 4, true, 1388⟩, ⟨12, 4340, 13, false, 68⟩, ⟨13, 31266, 6, false, 15908⟩, ⟨14, 2160, 6, false, 72⟩, ⟨15, 20060, 9, false, 15908⟩, ⟨20, 19488, 14, false, 68⟩, ⟨26, 31650, 3, true, 1388⟩, ⟨28, 2492, 0, true, 1388⟩, ⟨30, 25442, 15, false, 68⟩, ⟨39, 30552, 12, false, 68⟩, ⟨41, 2226, 7, false, 68⟩, ⟨42, 26594, 4, true, 1388⟩, ⟨52, 30858, 2, false, 68⟩, ⟨53, 31200, 6, false, 68⟩, ⟨54, 26210, 9, true, 1388⟩, ⟨59, 25868, 11, true, 1388⟩, ⟨62, 19488, 14, false, 68⟩, ⟨69, 20060, 9, false, 15908⟩, ⟨98, 3066, 5, false, 754⟩, ⟨103, 28397, 15, true, 6932⟩, ⟨107, 7179, 8, false, 995⟩, ⟨112, 28840, 13, true, 2608⟩, ⟨113, 28026, 14, true, 1388⟩, ⟨114, 4662, 10, true, 1093⟩, ⟨117, 39936, 14, false, 754⟩]),
  (34, [⟨0, 31032, 3, true, 68⟩, ⟨1, 17954, 0, false, 17954⟩, ⟨2, 30240, 12, false, 2⟩, ⟨3, 19746, 14, false, 1388⟩, ⟨4, 25220, 1, true, 68⟩, ⟨5, 30528, 2, false, 740⟩, ⟨6, 2852, 10, false, 1388⟩, ⟨7, 4608, 10, false, 740⟩, ⟨8, 25988, 1, false, 15932⟩, ⟨9, 25892, 2, false, 1388⟩, ⟨10, 17540, 8, false, 15932⟩, ⟨11, 26610, 9, false, 17954⟩, ⟨12, 4320, 4, false, 2⟩, ⟨13, 31250, 6, false, 1388⟩, ⟨14, 2180, 13, true, 68⟩, ⟨15, 20040, 8, true, 68⟩, ⟨17, 31032, 3, true, 68⟩, ⟨18, 31634, 4, false, 1052⟩, ⟨20, 19508, 7, false, 1052⟩, ⟨25, 19746, 14, false, 1388⟩, ⟨30, 25458, 14, false, 1032⟩, ⟨34, 31032, 3, true, 68⟩, ⟨44, 4988, 10, false, 1052⟩, ⟨47, 4410, 12, false, 1032⟩, ⟨98, 3050, 10, true, 182⟩, ⟨103, 28405, 2, true, 7659⟩, ⟨107, 7186, 5, false, 927⟩, ⟨112, 28831, 7, false, 3596⟩, ⟨114, 4677, 10, true, 905⟩, ⟨115, 18420, 9, true, 1943⟩, ⟨117, 39956, 0, true, 7124⟩, ⟨120, 32269, 3, true, 1259⟩]),
  (42, [⟨0, 30978, 1, false, 786⟩, ⟨1, 17946, 14, true, 1412⟩, ⟨2, 30330, 12, false, 290⟩, ⟨3, 19754, 2, false, 17900⟩, ⟨4, 25250, 8, false, 1338⟩, ⟨5, 30572, 2, false, 1052⟩, ⟨7, 4652, 10, true, 1412⟩, ⟨8, 25922, 15, false, 290⟩, ⟨9, 25848, 2, false, 1032⟩, ⟨10, 17570, 6, false, 1052⟩, ⟨11, 26520, 15, false, 1032⟩, ⟨13, 31220, 15, false, 1052⟩, ⟨14, 2210, 6, false, 1032⟩, ⟨15, 20130, 12, false, 1052⟩, ⟨17, 30978, 1, false, 786⟩, ⟨31, 4922, 4, false, 290⟩, ⟨32, 30330, 12, false, 290⟩, ⟨33, 20040, 8, true, 68⟩, ⟨35, 25922, 15, false, 290⟩, ⟨54, 26234, 6, true, 1412⟩, ⟨98, 3020, 0, false, 3020⟩, ⟨101, 32284, 4, true, 760⟩, ⟨114, 4593, 10, true, 1257⟩])
]

def depthFiveADPBQColumnBlock308 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock308 depthFiveADPBQColumnExceptions308

private theorem depthFiveADPBQColumnBlock308_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 308 depthFiveADMHQColumnBlock308 depthFiveADPBQColumnExceptions308 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock308_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 308 depthFiveADPBQColumnBlock308 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock308_checked depthFiveADPBQColumnBlock308_reuse

def depthFiveADPBQColumnExceptions309 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock309 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock309 depthFiveADPBQColumnExceptions309

private theorem depthFiveADPBQColumnBlock309_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 309 depthFiveADMHQColumnBlock309 depthFiveADPBQColumnExceptions309 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock309_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 309 depthFiveADPBQColumnBlock309 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock309_checked depthFiveADPBQColumnBlock309_reuse

def depthFiveADPBQColumnExceptions310 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock310 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock310 depthFiveADPBQColumnExceptions310

private theorem depthFiveADPBQColumnBlock310_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 310 depthFiveADMHQColumnBlock310 depthFiveADPBQColumnExceptions310 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock310_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 310 depthFiveADPBQColumnBlock310 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock310_checked depthFiveADPBQColumnBlock310_reuse

def depthFiveADPBQColumnExceptions311 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock311 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock311 depthFiveADPBQColumnExceptions311

private theorem depthFiveADPBQColumnBlock311_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 311 depthFiveADMHQColumnBlock311 depthFiveADPBQColumnExceptions311 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock311_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 311 depthFiveADPBQColumnBlock311 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock311_checked depthFiveADPBQColumnBlock311_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
