module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part85 : List SubgroupSolutionColumn := [
  ⟨⟨5968, 7997, #v[
    (14, 0xc16a4300b4260988a), (14, 0x164591b0435100b42a), (14, 0xc16a1a1811a682c27),
    (14, 0xcd3c0896c0290ac24), (14, 0xcd3c0896c02881824), (14, 0xc46a48d4853051204),
    (14, 0xc16a4300b42b82c27), (14, 0x1700a0302342b6ac8a), (14, 0xc46a48d4410d39204),
    (14, 0x1045120b0a48b0b604), (14, 0xc16a1a1811ab21827), (14, 0xcd3c0880920981824)
  ]⟩, 0x63cca9b38cd1⟩,
  ⟨⟨5968, 8256, #v[
    (14, 0x888248622a0121827), (14, 0x8882489234ed484e4), (14, 0x88821a80b60a6a427),
    (14, 0x88821a80c14d484e4), (14, 0x88821a80b6078248a), (14, 0x88824892355049144),
    (14, 0x88821a9684870a08a), (14, 0x88821ab0a9a12188a), (14, 0x88821a80c0f049144),
    (14, 0x88821ab09e0121827), (14, 0x88821a669c2d82c27), (14, 0x88824892360a8248a)
  ]⟩, 0x782f29b38cd1⟩,
  ⟨⟨5968, 9658, #v[
    (14, 0xc16adaa0b4c4411a7), (14, 0xc1505a9825a16a886), (13, 0x104112d5b4896c02a),
    (14, 0xc169887805614060a), (14, 0xc1392096a08d22a0b), (13, 0x104c124340296c087),
    (13, 0x1041101585a86c087), (14, 0x1700ac2a804cd491a7), (13, 0x104c10d5b4896c02a),
    (14, 0x1046ada60b4e45b550), (13, 0x104c10d312086c02a), (13, 0x1041101334896c02a)
  ]⟩, 0x583b39b38cd1⟩,
  ⟨⟨5968, 12882, #v[
    (14, 0x2482dab811700a207), (13, 0xb819a4590d0405a8), (14, 0xc13120b82144485a8),
    (14, 0xc1312060ac2654029), (14, 0x24818866856d221aa), (13, 0xb82c2d5b4c4485a8),
    (14, 0x2481886684c482607), (13, 0x609890304cd4c029), (13, 0x60ada434170405a8),
    (13, 0x60ada4590d0405a8), (13, 0x6098905c170405a8), (13, 0xb82c2d5b4c444029)
  ]⟩, 0x7a83e2b38cd1⟩,
  ⟨⟨5968, 21902, #v[
    (13, 0x62288d490cd23486), (13, 0x621c304416d23486), (13, 0x621c30440c48120b),
    (14, 0xc43860909a018050a), (13, 0xb6a9a1405648120b), (14, 0xc4511a869d2d23486),
    (14, 0xc432e044c0c48120b), (13, 0xb69e044c16d23486), (13, 0xb69e044c0c48120b),
    (14, 0xc4511a6540c48120b), (13, 0xb69e04410cd23486), (14, 0xc438607590cd23486)
  ]⟩, 0xe56a1cb38cd1⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part85_checked :
    depthFiveMHNGSubgroupColumns14Part85.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part85_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part85 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part85_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
