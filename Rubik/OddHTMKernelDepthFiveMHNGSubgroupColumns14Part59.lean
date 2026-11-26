module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part59 : List SubgroupSolutionColumn := [
  ⟨⟨2215, 4204, #v[
    (13, 0x14b504411704b570), (14, 0x2809950484c4484d0), (13, 0x14050d434d04b570),
    (13, 0x14050d49170404d0), (13, 0x14050d490c143570), (13, 0x14b504410c143570),
    (14, 0x280a1a7584c4484d0), (14, 0x2651121404c4484d0), (14, 0x26511104416143570),
    (13, 0x14050d43564484d0), (13, 0x14050d434d0404d0), (13, 0x140524410c143570)
  ]⟩, 0xa547f0dcbaa0⟩,
  ⟨⟨2215, 12380, #v[
    (14, 0xe43112d3408b819a6), (14, 0xe45b5105860b0ada6), (14, 0x141305043060b0988b),
    (14, 0xe45b510586066ac8b), (14, 0xe45b5103342b6ac8b), (14, 0x141305045c08b819a6),
    (14, 0xe43112d591a6819a6), (14, 0x1415c1243060b0ada6), (14, 0xe43112d340860988b),
    (14, 0xe431101311a6819a6), (14, 0x141305043060b0ada6), (14, 0x141305305860b0ada6)
  ]⟩, 0x3770e2dcbaa0⟩,
  ⟨⟨2215, 30610, #v[
    (14, 0x16182c268056148510), (14, 0xd022208691305916d), (14, 0xd022208691045b4cd),
    (14, 0xcd0988b0b56d40510), (14, 0xcd0ada60b56d40510), (14, 0xcd09886690d04c130),
    (14, 0xcd0adab804cd40510), (14, 0x16182c268056144130), (14, 0x161819ab804cd40510),
    (14, 0x1646a089691045b4cd), (14, 0xd0224298052d334cd), (14, 0xcd0adab8056148510)
  ]⟩, 0x83a74edcbaa0⟩,
  ⟨⟨2233, 35034, #v[
    (14, 0xf0335614116d0a48d), (14, 0xf0585704916d0a48d), (14, 0xf033561410c46a08d),
    (14, 0x10d224904052d54161), (14, 0xf058570434cd0a48d), (14, 0x124820904b524390c1),
    (14, 0x14d341644b4cd0a48d), (14, 0x10d224904b524390c1), (14, 0x10d221a4441103c161),
    (14, 0xf0334cd441646a08d), (14, 0xf0584c1410c46a08d), (14, 0x10d221a444121510c1)
  ]⟩, 0x81337e7e9ca0⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part59_checked :
    depthFiveMHNGSubgroupColumns14Part59.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part59_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part59 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
