module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnSupport
public import Rubik.OddHTMKernelDepthFiveADMHQColumnCheckedPart108
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQColumnExceptions432 : ADPBQColumnExceptions := [
  (42, [⟨0, 240, 2, false, 2⟩, ⟨1, 35210, 4, false, 1388⟩, ⟨2, 16080, 9, true, 68⟩, ⟨3, 27690, 8, false, 17954⟩, ⟨4, 16460, 9, false, 15932⟩, ⟨5, 27408, 9, false, 330⟩, ⟨7, 27452, 7, false, 1388⟩, ⟨8, 620, 11, true, 68⟩, ⟨10, 650, 11, false, 330⟩, ⟨11, 35180, 1, false, 1028⟩, ⟨12, 16170, 3, false, 1028⟩, ⟨13, 27600, 5, false, 330⟩, ⟨14, 16490, 8, false, 1028⟩, ⟨15, 330, 0, false, 330⟩, ⟨23, 30330, 12, false, 290⟩, ⟨24, 35210, 4, false, 1388⟩, ⟨33, 30330, 12, false, 290⟩, ⟨41, 25922, 15, false, 290⟩, ⟨56, 2808, 10, false, 2762⟩, ⟨60, 16170, 3, false, 1028⟩, ⟨82, 17298, 7, false, 290⟩])
]

def depthFiveADPBQColumnBlock432 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock432 depthFiveADPBQColumnExceptions432

private theorem depthFiveADPBQColumnBlock432_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 432 depthFiveADMHQColumnBlock432 depthFiveADPBQColumnExceptions432 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock432_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 432 depthFiveADPBQColumnBlock432 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock432_checked depthFiveADPBQColumnBlock432_reuse

def depthFiveADPBQColumnExceptions433 : ADPBQColumnExceptions := [
  (49, [⟨1, 35142, 3, true, 5344⟩, ⟨2, 16225, 5, true, 5444⟩, ⟨3, 27761, 6, false, 6683⟩, ⟨4, 16437, 7, false, 6755⟩, ⟨6, 34687, 1, false, 5335⟩, ⟨7, 27496, 1, true, 5440⟩, ⟨8, 597, 0, true, 401⟩, ⟨9, 34696, 1, false, 5344⟩, ⟨11, 35157, 7, false, 11681⟩, ⟨12, 16241, 3, false, 11925⟩, ⟨13, 27745, 5, false, 5440⟩, ⟨14, 16422, 3, false, 5444⟩, ⟨15, 401, 0, false, 401⟩, ⟨20, 26483, 6, false, 6663⟩])
]

def depthFiveADPBQColumnBlock433 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock433 depthFiveADPBQColumnExceptions433

private theorem depthFiveADPBQColumnBlock433_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 433 depthFiveADMHQColumnBlock433 depthFiveADPBQColumnExceptions433 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock433_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 433 depthFiveADPBQColumnBlock433 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock433_checked depthFiveADPBQColumnBlock433_reuse

def depthFiveADPBQColumnExceptions434 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock434 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock434 depthFiveADPBQColumnExceptions434

private theorem depthFiveADPBQColumnBlock434_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 434 depthFiveADMHQColumnBlock434 depthFiveADPBQColumnExceptions434 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock434_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 434 depthFiveADPBQColumnBlock434 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock434_checked depthFiveADPBQColumnBlock434_reuse

def depthFiveADPBQColumnExceptions435 : ADPBQColumnExceptions := []

def depthFiveADPBQColumnBlock435 : ADPBQColumnBlock :=
  adpbqColumnBlockFromADMHQ depthFiveADMHQColumnBlock435 depthFiveADPBQColumnExceptions435

private theorem depthFiveADPBQColumnBlock435_reuse :
    checkADPBQColumnReuse depthFiveADPBQPrior 435 depthFiveADMHQColumnBlock435 depthFiveADPBQColumnExceptions435 = true := by
  decide +kernel

theorem depthFiveADPBQColumnBlock435_checked :
    checkADPBQColumnBlock depthFiveADPBQPrior 435 depthFiveADPBQColumnBlock435 = true :=
  checkADPBQColumnBlock_of_reuse depthFiveADPBQPrior_fromADMHQ depthFiveADMHQColumnBlock435_checked depthFiveADPBQColumnBlock435_reuse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
