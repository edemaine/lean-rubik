module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart24
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions96 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock96 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock96 depthFiveADPBQColumnExceptions96

private theorem depthFiveADPBQColumnBlock96_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 96 depthFiveADMHQColumnBlock96 depthFiveADPBQColumnExceptions96 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock96_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 96 depthFiveADPBQColumnBlock96 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock96_checked depthFiveADPBQColumnBlock96_reuse

def depthFiveADPBQColumnExceptions97 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock97 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock97 depthFiveADPBQColumnExceptions97

private theorem depthFiveADPBQColumnBlock97_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 97 depthFiveADMHQColumnBlock97 depthFiveADPBQColumnExceptions97 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock97_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 97 depthFiveADPBQColumnBlock97 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock97_checked depthFiveADPBQColumnBlock97_reuse

def depthFiveADPBQColumnExceptions98 : ADPBQColumnExceptions := [
  (34, [⟨0, 24626, 10, false, 6306⟩, ⟨1, 6194, 6, true, 1186⟩, ⟨2, 24740, 15, true, 1387⟩, ⟨3, 6306, 0, false, 6306⟩, ⟨4, 38040, 1, false, 2064⟩, ⟨5, 14468, 7, false, 12332⟩, ⟨6, 10512, 4, false, 2064⟩, ⟨7, 10628, 2, true, 1387⟩, ⟨8, 37674, 12, true, 1186⟩, ⟨10, 36460, 4, false, 3647⟩, ⟨11, 7404, 3, true, 2241⟩, ⟨12, 20663, 2, false, 2241⟩, ⟨13, 9537, 0, false, 9537⟩, ⟨14, 35644, 2, false, 2244⟩, ⟨15, 21407, 7, false, 9537⟩, ⟨19, 6194, 6, true, 1186⟩, ⟨20, 7506, 5, true, 1387⟩, ⟨21, 24740, 15, true, 1387⟩, ⟨24, 6194, 6, true, 1186⟩, ⟨26, 20552, 9, true, 1186⟩, ⟨27, 38040, 1, false, 2064⟩, ⟨28, 14594, 8, true, 1387⟩, ⟨32, 24740, 15, true, 1387⟩, ⟨35, 37674, 12, true, 1186⟩, ⟨51, 10628, 2, true, 1387⟩, ⟨57, 10512, 4, false, 2064⟩, ⟨94, 7590, 5, false, 297⟩])
]

def depthFiveADPBQColumnBlock98 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock98 depthFiveADPBQColumnExceptions98

private theorem depthFiveADPBQColumnBlock98_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 98 depthFiveADMHQColumnBlock98 depthFiveADPBQColumnExceptions98 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock98_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 98 depthFiveADPBQColumnBlock98 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock98_checked depthFiveADPBQColumnBlock98_reuse

def depthFiveADPBQColumnExceptions99 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock99 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock99 depthFiveADPBQColumnExceptions99

private theorem depthFiveADPBQColumnBlock99_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 99 depthFiveADMHQColumnBlock99 depthFiveADPBQColumnExceptions99 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock99_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 99 depthFiveADPBQColumnBlock99 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock99_checked depthFiveADPBQColumnBlock99_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
