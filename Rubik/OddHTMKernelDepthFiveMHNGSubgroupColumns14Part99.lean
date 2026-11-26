module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part99 : List SubgroupSolutionColumn := [
  ⟨⟨7106, 7564, #v[
    (13, 0x722c903120b0a1a8), (13, 0x722c905b48b82029), (13, 0x721a013402622429),
    (13, 0xa099a4585a6825a8), (13, 0xa0ac2d305a682029), (13, 0xa099a4334860a1a8),
    (13, 0xa0ac2d305ab22429), (14, 0xcb6ada43348b82029), (14, 0xc1434c4691a60b570),
    (13, 0x721a015920b0a1a8), (14, 0xe4340268050a0a1a8), (13, 0xa099a43348b82029)
  ]⟩, 0x5b87615709d9⟩,
  ⟨⟨7106, 14665, #v[
    (14, 0x8a2220969a01585a9), (14, 0xc440521534296a601), (14, 0x8a222096ac90305a9),
    (14, 0xc15b48a6adab0a201), (14, 0x870a1a82182d5b488), (14, 0x870a48882c2d5b488),
    (14, 0x8a2220969a0133488), (14, 0x870a48909890305a9), (14, 0x870a1a822e0133488),
    (14, 0x870a1a822e01585a9), (14, 0x8a2220809890305a9), (14, 0x8a224286ac90305a9)
  ]⟩, 0xc6b13a5709d9⟩,
  ⟨⟨7106, 15805, #v[
    (14, 0x286982b0c0f033428), (14, 0x2869826684e15b428), (14, 0x1013060b0a0870b510),
    (14, 0x28698266854430609), (14, 0x286982b0c0f058609), (14, 0x101306066a20a80530),
    (14, 0x2922c2b0c0f058609), (14, 0x2922c266854430609), (14, 0x286ae0b811415b428),
    (14, 0x286ae060c0f033428), (14, 0x29219a62355033428), (14, 0x1015c08b821a780530)
  ]⟩, 0x8a8dcb5709d9⟩,
  ⟨⟨7106, 29327, #v[
    (14, 0x10469e080c1303412d), (14, 0x30511a96ae0869829), (14, 0x303860822c2982da8),
    (14, 0x30386098188969829), (14, 0x104391b0334c44b56d), (14, 0x104505b0590d04356d),
    (14, 0x30511a809a09219a8), (14, 0x303860822c2822c29), (14, 0x303860822c28219a8),
    (14, 0x30511a809a0869829), (14, 0x30511a96982822c29), (14, 0x3038608219a882da8)
  ]⟩, 0x41f8755709d9⟩,
  ⟨⟨7118, 29325, #v[
    (13, 0x882430486096a5a9), (13, 0x90a0304408882088), (13, 0x882204411a822488),
    (14, 0xca6a48d491a822488), (14, 0xeb2208d43429221a9), (14, 0x110440875b4286a5a9),
    (14, 0x110329a14b4286a5a9), (13, 0x8822044c08882088), (13, 0x8824304408882088),
    (14, 0xca6a48d434286a5a9), (13, 0x882204411a8221a9), (13, 0x882204411a982088)
  ]⟩, 0xd78755469d9⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part99_checked :
    depthFiveMHNGSubgroupColumns14Part99.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part99_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part99 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part99_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
