module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns15Part38 : List SubgroupSolutionColumn := [
  ⟨⟨9025, 4402, #v[
    (14, 0x110410d04856d09829), (15, 0x18862202669c8922c28), (14, 0x110411644c0cd09829),
    (14, 0x1104c0c1404c4699a8), (14, 0x1104c170484c4699a8), (14, 0x110410d0440cd09829),
    (14, 0x110410d0484c4699a8), (14, 0x110410d0484c46ac29), (14, 0x110411644117022da8),
    (15, 0x18862202821da66ae09), (15, 0x18862202669c886ae09), (14, 0x121440c14056d09829)
  ]⟩, 0x8cdcb81d3971⟩,
  ⟨⟨9025, 8868, #v[
    (15, 0x4d03355009a0622a08), (15, 0x4d0334ed219a881c26), (15, 0x4d058544818866a889),
    (15, 0x4d0334ed219a909dab), (15, 0x4d0584e16982981c26), (15, 0x4d03355009a086a826),
    (15, 0x4d0334ed219ab81c89), (15, 0x4d0334ed22c2b22a08), (15, 0x4d0334ed22c2981c26),
    (15, 0x4d0334ed22c28229ab), (15, 0x4d03355009a0b6a889), (15, 0x4d0334ed219a609e08)
  ]⟩, 0x528ef11d3971⟩,
  ⟨⟨9025, 13073, #v[
    (15, 0x10d00c0878208782da7), (15, 0x10d00c08781a0a0a5a7), (15, 0x11013c03009a0a22daa),
    (15, 0x112d385a169827699aa), (15, 0x11013c0300a5aa22207), (15, 0x10d00c0878260709a0a),
    (15, 0x10d00c08781a072260a), (15, 0x11013c0300a5a70a1aa), (15, 0x112d512048188781a07),
    (15, 0x11013c03009a070ae07), (15, 0x10d00c0878260a219a7), (15, 0x10d00c08782c876a1a7)
  ]⟩, 0x85ee2a1d3971⟩,
  ⟨⟨9025, 35709, #v[
    (15, 0x10cd09c260aa0922a04), (15, 0x10cd0a88881c8b09e04), (15, 0x10cd3850d5408b09e04),
    (15, 0x11013b4cd3b42b22a04), (15, 0x10cd3850d3b42b22a04), (15, 0x10cd09c2869c2b22a04),
    (15, 0x10cd09c2b81c2822a04), (15, 0x10cd511105342b22a04), (15, 0x10cd09c2609da909e04),
    (15, 0x10cd511103c08b09e04), (15, 0x10cd0a88b69c8809e04), (15, 0x11013b4cd5408b09e04)
  ]⟩, 0x73054f1d3971⟩,
  ⟨⟨9025, 35835, #v[
    (15, 0x1a0a221a982a0143564), (15, 0x1a0a221a981da4484c4), (15, 0x1a0a2248881da4484c4),
    (15, 0x1a070a42922890404c4), (15, 0x202782c8909c90404c4), (15, 0x202a699a822890404c4),
    (15, 0x1a070a20809c904b564), (15, 0x1a070a4286a9a4484c4), (15, 0x1a0a2248909c90404c4),
    (15, 0x1a070a20809c90404c4), (15, 0x1a070a2096a9a4484c4), (15, 0x1a070a20969e0143564)
  ]⟩, 0xa1c58f1d3971⟩,
  ⟨⟨9025, 36483, #v[
    (15, 0x4cd490ed5916438606), (15, 0x4cd304ed4c1703b42b), (15, 0x4cd304ed4c0c150606),
    (15, 0x4cd434e15b4c438606), (15, 0x4cd304ed410d03b42b), (15, 0x4cd305504b56d5342b),
    (15, 0x4cd435443056150606), (15, 0x4cd305504b4c438606), (15, 0x4cd304ed4116438606),
    (15, 0x4cd490ed590d03b42b), (15, 0x4cd434e13116438606), (15, 0x4cd305504056150606)
  ]⟩, 0xa0c7971d3971⟩
]

private theorem depthFiveMHNGSubgroupColumns15Part38_checked :
    depthFiveMHNGSubgroupColumns15Part38.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns15Part38_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns15Part38 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns15Part38_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
