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

def depthFiveMPDILProjectedRepairs229 : List CosetProjectedSolutionColumn := [
  ⟨⟨19683, 34347, #v[
    (19, 0x2d037b10d486092182d0c0c4), (20, 0x5a06f610cd305a621da96a490), (20, 0x5a06f610cd305a9229ab22090),
    (20, 0x5a06f610cd5c02809dab22090), (19, 0x2d037b0cd5c1248220122c90), (19, 0x2d037b124406092182d0c0c4),
    (19, 0x2d037b0cd305048220122c90), (20, 0x5a06f610cd305a622a0822090), (19, 0x2d037b161341248220122c90),
    (19, 0x2d037b1613410d2208d81890), (20, 0x5a06f610cd5c0296a82622090), (19, 0x2d037b0cd5c10d2260122c90)
  ]⟩, #v[31, 52, 41, 20, 28, 49, 23, 44], #v[39, 3, 5, 18, 10, 8, 47, 26]⟩
]

def depthFiveMPDILRepairs229 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs229.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs229_checked :
    depthFiveMPDILProjectedRepairs229.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs229_checked :
    depthFiveMPDILRepairs229.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs229_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
