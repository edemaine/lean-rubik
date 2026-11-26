module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part94 : List SubgroupSolutionColumn := [
  ⟨⟨6644, 33064, #v[
    (14, 0x208099ab6a20b690cd), (14, 0x161405015912d225a4), (14, 0x208099ab6a42b2416d),
    (14, 0xcd4350d5c124821a4), (14, 0x161405013410d225a4), (14, 0x208099a62202b2416d),
    (14, 0x1614050134124821a4), (14, 0xcd4350d30504821a4), (14, 0xcd4352458504821a4),
    (14, 0x2096ada62202b2416d), (14, 0xcd4350d5c10d225a4), (14, 0x1614b50d30504821a4)
  ]⟩, 0x650be6577819⟩,
  ⟨⟨6644, 39839, #v[
    (14, 0x296ac8d505a982da1), (14, 0x1a82202b218270a5a6), (14, 0x280988d505a982da1),
    (14, 0x1a82202682c2a2208b), (14, 0x1a822026819a76a1a6), (14, 0x280ada13b48882da1),
    (14, 0x1a8225ab819a76a1a6), (14, 0x1a82202b22e0a6a48b), (14, 0x280988d505a8219a1),
    (14, 0x280ada154029219a1), (14, 0x296ac8d505a8219a1), (14, 0x2969a043c029219a1)
  ]⟩, 0xd622c7577819⟩,
  ⟨⟨6659, 7973, #v[
    (14, 0x1a909c89804d04c0c4), (14, 0x890ae0669c305b52d), (14, 0x8881a0669c305b52d),
    (14, 0x1a66a1a453521440c4), (14, 0x890982622a043352d), (14, 0x8882c860a9a15910d),
    (14, 0x8882c8b828303110d), (14, 0x890ae0669c303110d), (14, 0x8881a0b0a9a15910d),
    (14, 0x1a66a4905112d40564), (14, 0x1a90a829690cd40564), (14, 0x8881a0669c303110d)
  ]⟩, 0xcfc0a9d3aa19⟩,
  ⟨⟨6668, 9458, #v[
    (14, 0x8d410c45060b0b4ca), (14, 0x8d4110a09c3033489), (13, 0x46a08b69da131208),
    (13, 0x46a60b2283033489), (13, 0x46a60b21c8d59208), (14, 0x8d410c4391a853489),
    (13, 0x46a0862283033489), (13, 0x46a606829a15b489), (13, 0x46a08621c8d59208),
    (14, 0x8d3282b829a131208), (13, 0x46a606829a131208), (14, 0x8d3adab09c3033489)
  ]⟩, 0x7740b98b7a19⟩,
  ⟨⟨6668, 26871, #v[
    (13, 0x8820888050d22088), (13, 0x90a209691100a5a9), (14, 0x110410ca691100a5a9),
    (14, 0xca6a029241016a1a9), (13, 0x90a429241016a488), (14, 0x11032829241016a488),
    (13, 0x90a429241016a1a9), (14, 0xeb221a8241016a1a9), (13, 0x882609691100a5a9),
    (13, 0x8826080b5300a5a9), (13, 0x8820890b5300a5a9), (14, 0xeb221a8241016a488)
  ]⟩, 0xa6e5d8b7a19⟩,
  ⟨⟨6668, 39341, #v[
    (13, 0xd3353009e045b489), (14, 0x29222060a6044c0d0), (14, 0x29224266a430440d0),
    (13, 0xd5852481c8d33489), (13, 0xd585248283059208), (14, 0x1a66a087234cd229ab),
    (13, 0xd3350481c8d33489), (13, 0xd3353009e0431208), (13, 0xd335048283059208),
    (13, 0xd5850d22a045b489), (14, 0x286a08b225a140570), (14, 0x286a08b2203048570)
  ]⟩, 0x29c1778b7a19⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part94_checked :
    depthFiveMHNGSubgroupColumns14Part94.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part94_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part94 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part94_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
