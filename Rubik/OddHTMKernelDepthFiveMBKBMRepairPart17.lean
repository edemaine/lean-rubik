module

public import Rubik.OddHTMKernelDepthFiveMBKBMRepairModel
public import Rubik.OddHTMProjectedCosetWords
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false

def depthFiveMBKBMProjectedRepairs17 : List CosetProjectedSolutionColumn := [
  ⟨⟨1178, 10093, #v[
    (19, 0x302a0b028690cd82e0134141), (19, 0x302a0b028690cd8182d5c141), (19, 0x302a0b0292416d8182d5c141),
    (20, 0x60541604ca804cd82da4334e1), (19, 0x302a0b029240c122c2d5c141), (19, 0x302a0b0286916122c905b4e1),
    (20, 0x60541604c1391a869da44360b), (20, 0x60541604cd385aa240e430550), (20, 0x60541604c1391a92282d40486),
    (20, 0x60541604cd385a70b4e1310f0), (20, 0x60541604c150608829a44360b), (19, 0x302a0b0286916121a0134141)
  ]⟩, #v[20, 28, 44, 52, 41, 49, 23, 31], #v[8, 5, 3, 10, 39, 26, 47, 18]⟩,
  ⟨⟨1300, 9007, #v[
    (20, 0x89c278a5a882e080a5a46c110), (20, 0x60541622096ac282248d09121), (20, 0x605416220809829826046c101),
    (20, 0x60541622096ac29826046c101), (20, 0x89c278a5a8818286a1a46c110), (20, 0x60541624286ac29826046c101),
    (20, 0x6054162209699a90a2046c101), (20, 0x6054162428699a88208d09121), (20, 0x3302a0b8cd0a5a438501585a6),
    (20, 0x60541624286ac282248d09121), (20, 0x6054162208098298208d09121), (20, 0x6054162208098282248d09121)
  ]⟩, #v[20, 28, 49, 52, 41, 31, 23, 44], #v[5, 39, 26, 10, 8, 18, 47, 3]⟩,
  ⟨⟨1300, 19167, #v[
    (20, 0x8a887625a882da13417021827), (20, 0x611446202821a096a1a46c110), (20, 0x611446202821a080a02d09130),
    (20, 0x611446202821a080a5a46c110), (20, 0x611446202982e096a1a46c110), (20, 0x611446202822c888242d09130),
    (20, 0x8a88762028219a1591646ac8a), (20, 0x61144625a9099a98242d09130), (20, 0x61144625a882e080a5a46c110),
    (20, 0x61144625a8818286a1a46c110), (20, 0x611446202822c890a5a46c110), (20, 0x8a8876202822c305b4c46ac8a)
  ]⟩, #v[20, 28, 49, 52, 41, 31, 23, 44], #v[10, 39, 26, 5, 3, 18, 47, 8]⟩,
  ⟨⟨1300, 22687, #v[
    (20, 0x8a8876182909a0621da60ac2d), (20, 0x8a887618288188809da90ac2d), (20, 0x8a8876182882da881c298182d),
    (20, 0x8a887618288188809da88182d), (20, 0x8a88761828818866a88b0ac2d), (20, 0x8a88762e08219a881c298182d),
    (20, 0x8a887618288188669c268182d), (20, 0x8a8876182882da60a9a60ac2d), (20, 0x8a887618290ac866a88b0ac2d),
    (20, 0x8a8876182909a0621dab8182d), (20, 0x89c8a619a869a0809da981a04), (20, 0x8a88762e0822c26828268182d)
  ]⟩, #v[20, 28, 49, 52, 41, 31, 23, 44], #v[18, 3, 26, 10, 8, 5, 47, 39]⟩
]

def depthFiveMBKBMRepairPart17 : List CosetSolutionColumn := depthFiveMBKBMProjectedRepairs17.map CosetProjectedSolutionColumn.column

private theorem depthFiveMBKBMProjectedRepairs17_checked :
    depthFiveMBKBMProjectedRepairs17.all (CosetProjectedSolutionColumn.check depthFiveMBKBMUndo 20) = true := by
  decide +kernel

theorem depthFiveMBKBMRepairPart17_checked :
    depthFiveMBKBMRepairPart17.all (CosetSolutionColumn.check depthFiveMBKBMUndo 20) = true :=
  cosetProjectedSolutionColumns_checked depthFiveMBKBMProjectedRepairs17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
