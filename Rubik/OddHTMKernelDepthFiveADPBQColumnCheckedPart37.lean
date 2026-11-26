module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart37
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions148 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock148 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock148 depthFiveADPBQColumnExceptions148

private theorem depthFiveADPBQColumnBlock148_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 148 depthFiveADMHQColumnBlock148 depthFiveADPBQColumnExceptions148 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock148_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 148 depthFiveADPBQColumnBlock148 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock148_checked depthFiveADPBQColumnBlock148_reuse

def depthFiveADPBQColumnExceptions149 : ADPBQColumnExceptions := [
  (1, [⟨0, 21407, 7, false, 9537⟩, ⟨1, 7404, 3, true, 2241⟩, ⟨2, 20663, 2, false, 2241⟩, ⟨3, 9537, 0, false, 9537⟩, ⟨4, 35644, 2, false, 2244⟩, ⟨5, 10628, 2, true, 1387⟩, ⟨6, 12312, 3, false, 2236⟩, ⟨8, 36460, 4, false, 3647⟩, ⟨9, 10512, 4, false, 2064⟩, ⟨10, 37674, 12, true, 1186⟩, ⟨11, 6194, 6, true, 1186⟩, ⟨12, 24740, 15, true, 1387⟩, ⟨13, 6306, 0, false, 6306⟩, ⟨14, 38040, 1, false, 2064⟩, ⟨15, 24626, 10, false, 6306⟩, ⟨20, 9532, 5, false, 2241⟩, ⟨23, 14594, 8, true, 1387⟩, ⟨29, 10628, 2, true, 1387⟩, ⟨33, 14594, 8, true, 1387⟩, ⟨40, 6194, 6, true, 1186⟩, ⟨41, 7506, 5, true, 1387⟩, ⟨42, 6194, 6, true, 1186⟩, ⟨60, 24740, 15, true, 1387⟩, ⟨61, 10512, 4, false, 2064⟩, ⟨62, 9532, 5, false, 2241⟩, ⟨64, 12426, 5, true, 1382⟩, ⟨82, 14900, 15, true, 1382⟩])
]

def depthFiveADPBQColumnBlock149 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock149 depthFiveADPBQColumnExceptions149

private theorem depthFiveADPBQColumnBlock149_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 149 depthFiveADMHQColumnBlock149 depthFiveADPBQColumnExceptions149 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock149_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 149 depthFiveADPBQColumnBlock149 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock149_checked depthFiveADPBQColumnBlock149_reuse

def depthFiveADPBQColumnExceptions150 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock150 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock150 depthFiveADPBQColumnExceptions150

private theorem depthFiveADPBQColumnBlock150_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 150 depthFiveADMHQColumnBlock150 depthFiveADPBQColumnExceptions150 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock150_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 150 depthFiveADPBQColumnBlock150 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock150_checked depthFiveADPBQColumnBlock150_reuse

def depthFiveADPBQColumnExceptions151 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock151 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock151 depthFiveADPBQColumnExceptions151

private theorem depthFiveADPBQColumnBlock151_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 151 depthFiveADMHQColumnBlock151 depthFiveADPBQColumnExceptions151 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock151_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 151 depthFiveADPBQColumnBlock151 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock151_checked depthFiveADPBQColumnBlock151_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
