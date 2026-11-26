module

public import Rubik.OddHTMKernelDepthFiveMHNGMRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMHNGMProjectedRepairs32 : List CosetProjectedSolutionColumn := [
  ⟨⟨27256, 22948, #v[
    (20, 0x624cd3b1245b52d5c104685a9), (20, 0x624cd3b10d5852159124685a9), (20, 0x624cd3b10d3350159124685a9),
    (20, 0x624cd3b10d3350134104685a9), (20, 0x62ccd3b0e1410cd0ac8b24150), (20, 0x624cd3b10d3352d5c13023488),
    (20, 0x624cd3b124311245851023488), (20, 0x624cd3b10d335013413023488), (20, 0x624cd3b10d3352d3051023488),
    (20, 0x624cd3b10d3352d5c104685a9), (20, 0x624cd3b1245b50134104685a9), (20, 0x62ccd3b0e141141822015b510)
  ]⟩, #v[44, 31, 52, 23, 49, 28, 41, 20], #v[18, 3, 47, 5, 10, 8, 39, 26]⟩,
  ⟨⟨27256, 40020, #v[
    (20, 0x619a761c2923524585015860a), (20, 0x619a761c2868501341215860a), (20, 0x619a761c286852d5c1215860a),
    (20, 0x619a761c2868501591303060a), (20, 0x619a761c2868501341103060a), (20, 0x619a761c286852d3052d311a7),
    (20, 0x619a761c292350d305015860a), (20, 0x619a761c286850159104591a7), (20, 0x619a761c286852d305015860a),
    (20, 0x619a761c292350d3052d311a7), (20, 0x619a761c29235245852d311a7), (20, 0x438ce330ed491213110d44029)
  ]⟩, #v[44, 31, 52, 23, 49, 28, 41, 20], #v[47, 3, 26, 8, 39, 10, 18, 5]⟩
]

def depthFiveMHNGMRepairs32 : List CosetSolutionColumn := depthFiveMHNGMProjectedRepairs32.map CosetProjectedSolutionColumn.column

private theorem depthFiveMHNGMProjectedRepairs32_checked :
    depthFiveMHNGMProjectedRepairs32.all (CosetProjectedSolutionColumn.check depthFiveMHNGMUndo 20) = true := by
  decide +kernel

theorem depthFiveMHNGMRepairs32_checked :
    depthFiveMHNGMRepairs32.all (CosetSolutionColumn.check depthFiveMHNGMUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMHNGMProjectedRepairs32_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
