module

public import Rubik.OddHTMKernelDepthFiveMPDILRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMPDILProjectedRepairs83 : List CosetProjectedSolutionColumn := [
  ⟨⟨6303, 13042, #v[
    (20, 0x42cb171a0609da96848a225ab), (20, 0x42cb171a0609da80b607821ab), (20, 0x42cb171a0609da96848a22026),
    (20, 0x42cb171a060aa0b22a0121826), (20, 0x42cb171a0869c2869c2d819ab), (20, 0x42cb171a0609dab0a9a122dab),
    (20, 0x42cb171a060aa0b21da122dab), (20, 0x42cb171a0609da669c2d82c26), (20, 0x42cb171a0609da669c2d819ab),
    (20, 0x42cb171a0869c2b80487225ab), (20, 0x42cb171a060aa082360a821ab), (20, 0x42cb171a0609da80b60a6a426)
  ]⟩, #v[23, 28, 49, 44, 20, 41, 52, 31], #v[8, 26, 3, 39, 5, 47, 10, 18]⟩
]

def depthFiveMPDILRepairs83 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs83.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs83_checked :
    depthFiveMPDILProjectedRepairs83.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs83_checked :
    depthFiveMPDILRepairs83.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs83_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
