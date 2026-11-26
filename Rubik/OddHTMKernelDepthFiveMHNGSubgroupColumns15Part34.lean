module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns15Part34 : List SubgroupSolutionColumn := [
  ⟨⟨7433, 2528, #v[
    (14, 0x28819b00b5644c164), (14, 0x290adb00b4d044164), (15, 0x52142824804c4410c4),
    (15, 0x4eb22db0240cd490c4), (14, 0x29098246917044164), (15, 0x5103360169a07590c4),
    (14, 0x2882c24804c44c164), (14, 0x2882c248056d490c4), (15, 0x4ca6ac246917044164),
    (14, 0x28819b00b4d044164), (15, 0x5103360169a090a144), (14, 0x2882c24804c4410c4)
  ]⟩, 0xe72760156ee1⟩,
  ⟨⟨7645, 844, #v[
    (15, 0x1c89240e482e0b240c1), (15, 0x10e44348721a0b240c1), (15, 0x10e44348721a0680561),
    (15, 0x10e44920782e0680561), (15, 0x10e44920782e0b240c1), (15, 0x10e44920a69886240c1),
    (15, 0x10e44348a0ac2b80561), (15, 0x1141485aa82e0b240c1), (15, 0x10e44348722c86240c1),
    (15, 0x10e4492078182b80561), (15, 0x1c88691500ac2b80561), (15, 0x1c89240e48182b80561)
  ]⟩, 0xbbc2d01d3d61⟩,
  ⟨⟨7645, 15844, #v[
    (15, 0x1a07099a722da821886), (15, 0x1a070ac2a82c8882c86), (15, 0x1a07099a72188882c86),
    (15, 0x1a07099a7218890ae0b), (15, 0x1a0a21a070ae080ae0b), (15, 0x1a07099a722da982c86),
    (15, 0x1a07099a72188881a0b), (15, 0x1a070a0876a0890ae0b), (15, 0x1a070a60a0a4890ae0b),
    (15, 0x1a07099aa0ae080ae0b), (15, 0x1a070ac2a81a080ae0b), (15, 0x1a070a08a8202921886)
  ]⟩, 0xbbc0531d3d61⟩,
  ⟨⟨7769, 22073, #v[
    (14, 0xc4505703410d33424), (14, 0x280c0c4385a622da6), (14, 0x280c16d3c026699a6),
    (14, 0x280c0c4385a62188b), (14, 0x280c0c45120b82c8b), (14, 0x8709a060a42624161),
    (14, 0x280c16d5348682c8b), (14, 0x2968564385a62188b), (14, 0x280c16d5348b22da6),
    (14, 0x8a219ab6a02624161), (14, 0x29684d03b48b2188b), (14, 0x8a22c2b0a206690c1)
  ]⟩, 0x8ef5c17b5a1⟩,
  ⟨⟨7893, 13312, #v[
    (15, 0x194d5910d0b4290c10d), (14, 0x1213110d0b4290c10d), (14, 0x1103352d0b4288112d),
    (15, 0x22066a08a0b42680510), (14, 0x11058521806098112d), (14, 0x1a9091ab81170484c4),
    (14, 0x1215b501806098112d), (14, 0x1215b52d0b4290c10d), (15, 0x2030311a4541045c12d),
    (14, 0x1213110d0b4288112d), (14, 0x1103352d0b4290c10d), (14, 0x11033501806098112d)
  ]⟩, 0x21ef2aa1ade1⟩,
  ⟨⟨7893, 30053, #v[
    (15, 0x18904b4cd0988968541), (15, 0x1a0980524534303356d), (14, 0x1a8811102202b8208d),
    (15, 0x2c860c02a821a68116d), (15, 0x18904b561819a8810e1), (15, 0x18904b4cd0ada8810e1),
    (14, 0x1a881121824862248d), (15, 0x18904057022e0868541), (15, 0x1a0b0c0276a426234cd),
    (14, 0x1a90c101824862248d), (15, 0x18904057021829810e1), (15, 0x1890404c1819a8810e1)
  ]⟩, 0x4cc1bda1ade1⟩
]

private theorem depthFiveMHNGSubgroupColumns15Part34_checked :
    depthFiveMHNGSubgroupColumns15Part34.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns15Part34_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns15Part34 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns15Part34_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
