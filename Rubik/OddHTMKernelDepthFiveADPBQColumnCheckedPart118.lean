module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart118
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions472 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock472 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock472 depthFiveADPBQColumnExceptions472

private theorem depthFiveADPBQColumnBlock472_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 472 depthFiveADMHQColumnBlock472 depthFiveADPBQColumnExceptions472 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock472_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 472 depthFiveADPBQColumnBlock472 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock472_checked depthFiveADPBQColumnBlock472_reuse

def depthFiveADPBQColumnExceptions473 : ADPBQColumnExceptions := [
  (18, [⟨0, 17880, 3, false, 2762⟩, ⟨1, 25290, 11, false, 2762⟩, ⟨2, 2778, 10, false, 1338⟩, ⟨3, 30290, 4, false, 1338⟩, ⟨5, 1368, 4, true, 68⟩, ⟨6, 26012, 11, false, 17900⟩, ⟨7, 31008, 4, false, 786⟩, ⟨8, 19700, 3, false, 17900⟩, ⟨10, 29588, 13, false, 1388⟩, ⟨11, 15452, 11, false, 1388⟩, ⟨12, 32640, 6, true, 68⟩, ⟨13, 15768, 11, false, 1032⟩, ⟨16, 30290, 4, false, 1338⟩, ⟨18, 27666, 5, true, 1412⟩, ⟨20, 290, 0, false, 290⟩, ⟨26, 27666, 5, true, 1412⟩, ⟨28, 16530, 3, true, 1412⟩, ⟨39, 29568, 14, true, 68⟩, ⟨44, 16130, 6, false, 1028⟩, ⟨86, 19532, 13, true, 1412⟩, ⟨88, 31560, 8, false, 290⟩, ⟨92, 19532, 13, true, 1412⟩, ⟨101, 8230, 14, false, 1067⟩, ⟨104, 2448, 9, false, 290⟩, ⟨105, 2448, 9, false, 290⟩, ⟨109, 2448, 9, false, 290⟩, ⟨117, 26643, 8, false, 868⟩]),
  (34, [⟨0, 17900, 0, false, 17900⟩, ⟨1, 25274, 2, false, 1338⟩, ⟨2, 2762, 0, false, 2762⟩, ⟨3, 30306, 2, false, 786⟩, ⟨5, 1388, 0, false, 1388⟩, ⟨6, 25992, 8, false, 2762⟩, ⟨7, 31028, 8, false, 17900⟩, ⟨8, 19680, 12, false, 786⟩, ⟨9, 1032, 0, false, 1032⟩, ⟨10, 29568, 14, true, 68⟩, ⟨11, 15432, 12, true, 68⟩, ⟨12, 32660, 1, false, 1388⟩, ⟨15, 32492, 13, false, 1052⟩, ⟨16, 30306, 2, false, 786⟩, ⟨20, 306, 11, false, 290⟩, ⟨21, 2762, 0, false, 2762⟩, ⟨26, 27650, 9, true, 1412⟩, ⟨36, 34578, 13, false, 290⟩, ⟨45, 29568, 14, true, 68⟩, ⟨87, 25488, 5, false, 290⟩, ⟨92, 19512, 3, false, 290⟩, ⟨97, 19512, 3, false, 290⟩, ⟨103, 36810, 3, true, 1164⟩, ⟨104, 2468, 0, true, 1412⟩, ⟨114, 11898, 5, true, 760⟩]),
  (58, [⟨0, 17946, 14, true, 1412⟩, ⟨1, 25250, 8, false, 1338⟩, ⟨3, 30330, 12, false, 290⟩, ⟨4, 4652, 10, true, 1412⟩, ⟨5, 1338, 0, false, 1338⟩, ⟨6, 25922, 15, false, 290⟩, ⟨9, 962, 6, false, 290⟩, ⟨11, 15362, 9, false, 786⟩, ⟨13, 15738, 2, false, 290⟩, ⟨14, 30194, 4, true, 1412⟩, ⟨15, 32468, 7, true, 1412⟩, ⟨20, 330, 0, false, 330⟩, ⟨31, 16170, 3, false, 1028⟩, ⟨39, 29538, 1, false, 330⟩, ⟨41, 15792, 8, false, 330⟩, ⟨54, 35180, 1, false, 1028⟩, ⟨68, 15428, 11, false, 1028⟩, ⟨107, 33446, 6, true, 3767⟩, ⟨114, 11972, 12, false, 6797⟩, ⟨120, 6058, 14, false, 1197⟩])
]

def depthFiveADPBQColumnBlock473 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock473 depthFiveADPBQColumnExceptions473

private theorem depthFiveADPBQColumnBlock473_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 473 depthFiveADMHQColumnBlock473 depthFiveADPBQColumnExceptions473 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock473_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 473 depthFiveADPBQColumnBlock473 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock473_checked depthFiveADPBQColumnBlock473_reuse

def depthFiveADPBQColumnExceptions474 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock474 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock474 depthFiveADPBQColumnExceptions474

private theorem depthFiveADPBQColumnBlock474_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 474 depthFiveADMHQColumnBlock474 depthFiveADPBQColumnExceptions474 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock474_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 474 depthFiveADPBQColumnBlock474 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock474_checked depthFiveADPBQColumnBlock474_reuse

def depthFiveADPBQColumnExceptions475 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock475 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock475 depthFiveADPBQColumnExceptions475

private theorem depthFiveADPBQColumnBlock475_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 475 depthFiveADMHQColumnBlock475 depthFiveADPBQColumnExceptions475 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock475_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 475 depthFiveADPBQColumnBlock475 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock475_checked depthFiveADPBQColumnBlock475_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
