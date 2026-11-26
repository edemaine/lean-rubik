module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHBNGSubgroupColumns14Part22 : List SubgroupSolutionColumn := [
  ⟨⟨1471, 4994, #v[
    (14, 0xe4584cd811a682087), (14, 0xc44060b805502202a), (14, 0xc4411a969da4590e1),
    (14, 0xc4406060b4e46a42a), (14, 0xc44c08921c9030541), (14, 0xc44c0886aa0158541),
    (14, 0xe4584cd811ab22487), (14, 0xc4411a96aa0158541), (14, 0x104824260c0ed4c141),
    (14, 0x1213060b09c8d4c0e1), (14, 0xc44060b804ed0a087), (14, 0xc44b4266914d0a087)
  ]⟩, 0x55cc78dcd898⟩,
  ⟨⟨1471, 6700, #v[
    (14, 0x28222066a60b6a888), (14, 0x28222066a0866a888), (14, 0x28222066a0880aa06),
    (14, 0x28222066a6086a82b), (14, 0x282220b0a1ab81c88), (14, 0x282220b0a4880aa06),
    (14, 0x28222066a0896a82b), (14, 0x28222066a08b0a9a9), (14, 0x2822426222086a82b),
    (14, 0x28224262242821e06), (14, 0x28222066a60921e06), (14, 0x282220b0a1a60a9a9)
  ]⟩, 0xb94e19dcd898⟩,
  ⟨⟨1471, 14098, #v[
    (14, 0xed334e15c0c123504), (14, 0xcd22da881da4304e1), (14, 0xcd22da909c90584e1),
    (14, 0xcd2188809c90584e1), (14, 0xcd2188969e0131141), (14, 0xcd22da882a0131141),
    (14, 0xed334e15c16d80524), (14, 0xed334e13056123504), (14, 0x1504114d4056123504),
    (14, 0xcd218896a9a4304e1), (14, 0x150410f0410cd80524), (14, 0xed33544310cd80524)
  ]⟩, 0x87b172dcd898⟩,
  ⟨⟨1471, 24271, #v[
    (14, 0xe1310cd4916d53430), (14, 0xe131161405703b430), (14, 0xe1311614b4cd53430),
    (14, 0x1a78188981124434e4), (14, 0x144305644c0d03b430), (14, 0x1a7818882350144144),
    (14, 0xe1310cd434cd53430), (14, 0xe15b4c1405703b430), (14, 0xe15b4c14b4cd53430),
    (14, 0x1445c0c44116d53430), (14, 0x1a782da92352d4b4e4), (14, 0x1a782da8685104c144)
  ]⟩, 0x5dd074dcd898⟩,
  ⟨⟨1841, 9399, #v[
    (13, 0x4818260b5213c0cd), (13, 0x482e0b241703850d), (13, 0x482e0b24124540cd),
    (13, 0x4818260b4c43c12d), (13, 0x4818260b5105056d), (13, 0x48182b805305056d),
    (13, 0x482e0b2410d3856d), (13, 0x4818260b56d5050d), (13, 0x482e06804cd5050d),
    (13, 0x482e0b240c15412d), (13, 0x48182b804cd5050d), (13, 0x482e06805305056d)
  ]⟩, 0xa1e8b92be958⟩,
  ⟨⟨2000, 35494, #v[
    (14, 0x880ae07221b022608), (14, 0x88098278202482208), (14, 0x880a2070982482208),
    (14, 0x880a42a82c246a489), (14, 0x880982a6a5b022608), (14, 0x880a20a218246a489),
    (14, 0x880982a6a5b022089), (14, 0x880a2070adb022089), (14, 0x880982a6a0246a489),
    (14, 0x880ae072242482208), (14, 0x880a4276ac2482208), (14, 0x880a2070adb022608)
  ]⟩, 0xaa0ccff0d598⟩
]

private theorem depthFiveMHBNGSubgroupColumns14Part22_checked :
    depthFiveMHBNGSubgroupColumns14Part22.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHBNGSubgroupColumns14Part22_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHBNGSubgroupColumns14Part22 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHBNGSubgroupColumns14Part22_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
