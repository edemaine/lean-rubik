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

def depthFiveMPDILProjectedRepairs0 : List CosetProjectedSolutionColumn := [
  ⟨⟨1, 26429, #v[
    (20, 0x5a06f605b0484c169a0681e08), (20, 0x5a06f605b0484c16ac8b6aa08), (20, 0x5a06f605b0440d00adab0a889),
    (20, 0x5a06f605b0440d00988b6aa08), (20, 0x5a06f605b0440d00ada66aa08), (20, 0x5a06f605b044164819ab0a889),
    (20, 0x5a06f605b044164819a66aa08), (20, 0x5a06f605b0485700988621c89), (20, 0x5a06f605b0440d00988621c89),
    (20, 0x5a06f605b04416482c2b81e08), (20, 0x5a06f605b0485700adab0a889), (20, 0x5a06f619a9691044b4870b4c1)
  ]⟩, #v[20, 23, 28, 31, 41, 44, 52, 49], #v[26, 8, 39, 18, 10, 47, 3, 5]⟩,
  ⟨⟨2, 7719, #v[
    (20, 0x5a06f62086821a6225a1219a6), (20, 0x42caf710c15b6066a20a684d0), (20, 0x5a06f626060a08b225a1219a6),
    (20, 0x5a06f62086821ab6a20122c8b), (20, 0x5a06f6208b225a6225a1219a6), (20, 0x5a06f626060a0868248d82da6),
    (20, 0x5a06f6208b2202b0a08d82da6), (20, 0x5a06f6208b2202b0a60122c8b), (20, 0x42caf710c15b6066a42a23570),
    (20, 0x5a06f6208682486821a1219a6), (20, 0x5a06f620868248b225a1219a6), (20, 0x5a06f6208b220266a20122c8b)
  ]⟩, #v[20, 23, 28, 31, 41, 49, 44, 52], #v[5, 18, 39, 3, 8, 10, 47, 26]⟩
]

def depthFiveMPDILRepairs0 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs0.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs0_checked :
    depthFiveMPDILProjectedRepairs0.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs0_checked :
    depthFiveMPDILRepairs0.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs0_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
