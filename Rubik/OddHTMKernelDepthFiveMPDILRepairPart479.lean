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

def depthFiveMPDILProjectedRepairs479 : List CosetProjectedSolutionColumn := [
  ⟨⟨39513, 25865, #v[
    (20, 0x42c71718272412d5348821da4), (20, 0x42c717188782c27241043b42d), (20, 0x42c7171887819aa691243b42d),
    (20, 0x42c717182a0b5303b48821da4), (20, 0x42c71724278260a805215342d), (20, 0x42c7171887240c43860b0a9a1),
    (20, 0x42c717182724101392090a9a4), (20, 0x42c717188d3c12d390c15342d), (20, 0x42c71718272412d3c0280a9a4),
    (20, 0x42c7171887819a7805215342d), (20, 0x42c71719a43c08981c2b22a01), (20, 0x42c717182a0b530540280a9a4)
  ]⟩, #v[52, 49, 20, 41, 44, 23, 28, 31], #v[26, 5, 47, 3, 39, 8, 10, 18]⟩,
  ⟨⟨39513, 26163, #v[
    (20, 0x5a06f62030490c18182b825ab), (20, 0x5a06f625a14117021a06825ab), (20, 0x5a06f62030434d021a0b22426),
    (20, 0x5a06f625a1410c18182b82026), (20, 0x42c717242d410cd21886821a6), (20, 0x5a06f625a1410c18182b825ab),
    (20, 0x5a06f62030434d021a0682026), (20, 0x5a06f62030434d021a06825ab), (20, 0x5a06f62030490c182e0682026),
    (20, 0x5a06f620304917021a0682026), (20, 0x5a06f62030490c182e0b22426), (20, 0x5a06f620304917021a06825ab)
  ]⟩, #v[52, 49, 20, 41, 44, 23, 28, 31], #v[26, 8, 18, 10, 5, 39, 47, 3]⟩,
  ⟨⟨39513, 32381, #v[
    (20, 0x5a06f610f03408a0a490540c4), (20, 0x5a06f610f0340872220150564), (20, 0x5a06f610f04c1443120a0c0c4),
    (20, 0x5a06f610f0410f03402a68564), (20, 0x5a06f610f0341414920a0c0c4), (20, 0x5a06f610f0410f05920a0c0c4),
    (20, 0x42c6f718266a5a68220121a08), (20, 0x5a06f610f0340e4485a70c0c4), (20, 0x5a06f610f0340872242d3c0c4),
    (20, 0x5a06f610f04c0e1305a70c0c4), (20, 0x42c6f7182b0a42b6a48d81889), (20, 0x5a06f610f04114d3348768564)
  ]⟩, #v[52, 49, 20, 41, 44, 23, 28, 31], #v[39, 10, 47, 8, 18, 5, 26, 3]⟩
]

def depthFiveMPDILRepairs479 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs479.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs479_checked :
    depthFiveMPDILProjectedRepairs479.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs479_checked :
    depthFiveMPDILRepairs479.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs479_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
