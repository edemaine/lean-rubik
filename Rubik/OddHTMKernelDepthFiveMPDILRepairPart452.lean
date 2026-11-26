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

def depthFiveMPDILProjectedRepairs452 : List CosetProjectedSolutionColumn := [
  ⟨⟨37857, 22317, #v[
    (20, 0x5a06f60561336044c0c124124), (20, 0x5a06f604cd5b6044c0c124124), (20, 0x5a06f604d033601440cd80521),
    (20, 0x5a06f62026825a62182d8182b), (20, 0x5a06f604cd304904856124124), (20, 0x5a06f6202b222060ada122c2b),
    (20, 0x5a06f604d0584904c0cd80521), (20, 0x5a06f610c1312066a5a180521), (20, 0x5a06f604cd30490440c124124),
    (20, 0x5a06f625ab825a62182d8182b), (20, 0x5a06f604d0336014856d80521), (20, 0x42cb17048d0c101485704850d)
  ]⟩, #v[52, 41, 44, 28, 31, 49, 20, 23], #v[18, 10, 47, 8, 5, 39, 3, 26]⟩
]

def depthFiveMPDILRepairs452 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs452.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs452_checked :
    depthFiveMPDILProjectedRepairs452.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs452_checked :
    depthFiveMPDILRepairs452.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs452_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
