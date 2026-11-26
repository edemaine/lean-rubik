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

def depthFiveMPDILProjectedRepairs375 : List CosetProjectedSolutionColumn := [
  ⟨⟨31248, 9299, #v[
    (19, 0x2d037b110440f04852443488), (19, 0x2d037b0260a5a1684ed33429), (19, 0x2d037b02b822048114d33429),
    (19, 0x2d037b0260a0300c1445b429), (19, 0x2d037b110440f04850d4b488), (19, 0x2d037b02b824300c1445b429),
    (19, 0x2d037b0260a0300c144311a8), (19, 0x2d037b0260a5a168550591a8), (19, 0x2d037b1100a42d0b5443116d),
    (19, 0x2d037b08b0a1a46854182028), (19, 0x2d037b1104414d4350443488), (19, 0x2d037b02b82204810f0591a8)
  ]⟩, #v[49, 28, 41, 44, 23, 31, 20, 52], #v[5, 39, 47, 26, 10, 8, 18, 3]⟩,
  ⟨⟨31248, 29157, #v[
    (20, 0x5a06f610c46a1aa22c305408b), (19, 0x2d037b12d405a482826221a1), (19, 0x2d037b101485a482826221a1),
    (19, 0x2d037b12d405a48282b6a5a1), (20, 0x5a06f6110169da4435415c029), (19, 0x2d037b1014402d21dab221a1),
    (19, 0x2d037b101485a48282b6a5a1), (20, 0x5a06f6112d21c90340e444029), (19, 0x2d037b1014402d22a066a5a1),
    (19, 0x2d037b12d4b49009e066a5a1), (20, 0x5a06f6110169da431150405a8), (20, 0x5a06f610c46a1a7099a138606)
  ]⟩, #v[49, 28, 41, 44, 23, 31, 20, 52], #v[26, 39, 18, 47, 10, 5, 8, 3]⟩,
  ⟨⟨31248, 37878, #v[
    (20, 0x5a06f604ed3356482830310cd), (20, 0x5a06f604e1310c169c3031164), (20, 0x5a06f604d0219a7225a138606),
    (20, 0x5a06f604d022087698305342b), (20, 0x5a06f604d022607219a138606), (20, 0x5a06f604ed3356481c8d5c16d),
    (20, 0x5a06f604e15b4d00a9a159164), (20, 0x5a06f604d0219aa0a0305408b), (20, 0x5a06f6050d21c904c144305a8),
    (20, 0x5a06f604d0219a7220305342b), (20, 0x5a06f604e15b564828305b4c4), (20, 0x5a06f604d02208a82da138606)
  ]⟩, #v[49, 28, 41, 44, 23, 31, 20, 52], #v[47, 18, 26, 39, 8, 5, 10, 3]⟩,
  ⟨⟨31250, 389, #v[
    (20, 0x5a06f610f04b48a0a6072188d), (20, 0x42cb1704f0440270ac2a8242d), (20, 0x5a06f610f0334e14c14d2248d),
    (20, 0x5a06f610f0404ed310e48208d), (20, 0x5a06f610f0405aa8182a8208d), (20, 0x42cb1704f0304f0435500a02d),
    (20, 0x5a06f610f0404ed5b4ed2248d), (20, 0x5a06f610f0405a7698878208d), (20, 0x5a06f610f04b487225aa2188d),
    (20, 0x5a06f610f0335444b4ed2248d), (20, 0x5a06f610f0334e1410e48208d), (20, 0x5a06f610f040550305448208d)
  ]⟩, #v[49, 28, 41, 44, 23, 20, 31, 52], #v[3, 5, 26, 18, 10, 47, 8, 39]⟩
]

def depthFiveMPDILRepairs375 : List CosetSolutionColumn := depthFiveMPDILProjectedRepairs375.map CosetProjectedSolutionColumn.column

private theorem depthFiveMPDILProjectedRepairs375_checked :
    depthFiveMPDILProjectedRepairs375.all (CosetProjectedSolutionColumn.check depthFiveMPDILUndo 20) = true := by
  decide +kernel

theorem depthFiveMPDILRepairs375_checked :
    depthFiveMPDILRepairs375.all (CosetSolutionColumn.check depthFiveMPDILUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMPDILProjectedRepairs375_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
