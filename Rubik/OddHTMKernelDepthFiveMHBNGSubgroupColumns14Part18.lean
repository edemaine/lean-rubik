module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHBNGSubgroupColumns14Part18 : List SubgroupSolutionColumn := [
  ⟨⟨1233, 7124, #v[
    (14, 0x28699a981c2a0c029), (13, 0x1434cd590ed0c029), (13, 0x143561310ed0c029),
    (13, 0x1434cd340e4685a8), (14, 0x28699a68196d0c029), (13, 0x1490c43054d0c029),
    (14, 0x28699ab22a04690eb), (13, 0x14916d340e4685a8), (14, 0x26540d033544685a8),
    (14, 0x26541643054d0c029), (13, 0x1435615b544685a8), (14, 0x28699a682830240ca)
  ]⟩, 0x1729d97cd990⟩,
  ⟨⟨1233, 8492, #v[
    (13, 0x76850d5b42d0ac2b), (13, 0xa811215860182e06), (13, 0x7685243409021a06),
    (14, 0xed0a1a62348d3a606), (13, 0xa81110306018182b), (13, 0xa811213342d0ac2b),
    (13, 0xa811105c09021a06), (14, 0xcb0c101586018182b), (14, 0xed099503060182e06),
    (14, 0xcb0c12d5b42d0ac2b), (14, 0xed099505c09021a06), (13, 0xa811103060182e06)
  ]⟩, 0x81f5a97cd990⟩,
  ⟨⟨1233, 8526, #v[
    (14, 0x28236068182622208), (14, 0x2780510505ab21a06), (14, 0x2780510505a68182b),
    (14, 0x282360682e066a608), (14, 0x288248d390c481e06), (14, 0x290a08d390c481e06),
    (14, 0x27805213c02621a06), (14, 0x28821a13b5616aa06), (14, 0x2780510505a682e06),
    (14, 0x2a691243b48b8182b), (14, 0x28236068182b6a089), (14, 0x27805103920b0ac2b)
  ]⟩, 0x5a07e97cd990⟩,
  ⟨⟨1233, 10979, #v[
    (14, 0x2d3b5644416123428), (14, 0x2d54161434cd80609), (14, 0xed218896860143524),
    (14, 0x860b56d21a0a80504), (14, 0x110310c13115044124), (14, 0x2d540cd4c16123428),
    (14, 0xed218880c0904b524), (14, 0x2d3b4d04b4cd80609), (14, 0x8b804cd22c8a24124),
    (14, 0x2d540cd410c123428), (14, 0x2d54161490c123428), (14, 0x2d540cd4116d80609)
  ]⟩, 0xd39ac27cd990⟩,
  ⟨⟨1233, 15659, #v[
    (13, 0x48055040561491ab), (13, 0x44b4cd31141821b0), (14, 0x865116d5b550225b0),
    (13, 0x4404c133550225b0), (13, 0x4405705c0f0225b0), (13, 0x4404c1584e1821b0),
    (13, 0x4804ed4c1704b426), (13, 0xd0aa014052159209), (13, 0xd0aa014052134028),
    (13, 0x4804ed410d04b426), (13, 0x4805504056143426), (13, 0x440570304e1821b0)
  ]⟩, 0x538b8b7cd990⟩,
  ⟨⟨1233, 20229, #v[
    (14, 0x862356d22e070988d), (14, 0x2882da96a9a134030), (14, 0x28818886a9a134030),
    (14, 0x862356d221aa2248d), (14, 0x8b684cd22e070988d), (14, 0x2909a082288d5c030),
    (14, 0x290ac886a9a134030), (14, 0x86234c48208a8208d), (14, 0x2909a0981da134030),
    (14, 0x2882da809c8d5c030), (14, 0x86234c4826072248d), (14, 0x28818892288d5c030)
  ]⟩, 0x637a8c7cd990⟩,
  ⟨⟨1233, 31229, #v[
    (13, 0x7219a8819a12342b), (14, 0x141340eb0ada12342b), (14, 0x109818880ada12342b),
    (14, 0x1413410d429a12342b), (14, 0xe4334eb2182d80606), (13, 0x722c282182d80606),
    (13, 0x7219a90ada12342b), (13, 0x722c29819a12342b), (14, 0xe43a4880ada12342b),
    (13, 0xa09a092182d80606), (13, 0x7219a882c2d80606), (13, 0xa0ac880ada12342b)
  ]⟩, 0x17b3167cd990⟩
]

private theorem depthFiveMHBNGSubgroupColumns14Part18_checked :
    depthFiveMHBNGSubgroupColumns14Part18.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHBNGSubgroupColumns14Part18_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHBNGSubgroupColumns14Part18 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHBNGSubgroupColumns14Part18_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
