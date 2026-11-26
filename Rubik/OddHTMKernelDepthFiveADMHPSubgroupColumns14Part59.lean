module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns14Part59 : List SubgroupSolutionColumn := [
  ⟨⟨766, 17462, #v[
    (13, 0x122608805a76988b), (14, 0x24304e44120922829), (14, 0x2441104804e13a48b),
    (14, 0x101412014b4288188b), (13, 0x1226090b48a099a6), (13, 0x122089805a76988b),
    (14, 0x24304e44120869da8), (14, 0x24305414b48809c29), (14, 0x24328280b48a099a6),
    (13, 0x1220882402a22c8b), (14, 0x243ada86920a6ada6), (13, 0x12208824027099a6)
  ]⟩, 0xe8ea23b9f850⟩,
  ⟨⟨767, 1301, #v[
    (13, 0x1221a9690eb21c24), (12, 0x9124434890a824), (12, 0x9124492080a824),
    (12, 0x910d4b4890a824), (13, 0x121d61485a821c24), (12, 0x910d405a821c24),
    (13, 0x121d614402921c24), (13, 0x12248621da448541), (13, 0x1224892412d42424),
    (13, 0x1221a80b53032c24), (13, 0x121950412080a824), (13, 0x1221a75c02921c24)
  ]⟩, 0x35cf90d5f850⟩,
  ⟨⟨767, 2990, #v[
    (12, 0x819a13282d81d21), (11, 0x40cd09d6d090c1), (10, 0x20b0c10d090c1),
    (10, 0x206685046c161), (12, 0x42c860c1246c161), (12, 0x3242b685046c161),
    (10, 0x20b0c1246c161), (12, 0x819a14c0885c161), (12, 0x42c860c10d090c1),
    (12, 0x42c8b8112d090c1), (11, 0x40cd0a60122141), (12, 0x819a14c0245b50b)
  ]⟩, 0x666ea8d5f850⟩,
  ⟨⟨767, 21990, #v[
    (14, 0x86685246ae0b6a427), (14, 0x302360b22c280a824), (14, 0x900adab2248d091a7),
    (14, 0x900988b0b6016a027), (14, 0x866850d0ac8b0a08a), (14, 0x302360682da921c24),
    (14, 0x866850d0ac866a427), (14, 0x30236068188821c24), (14, 0x302360b219a921c24),
    (14, 0x866850d09a0b6a427), (14, 0xc4828290988d4c0c4), (14, 0x8b0c12d0ac8b0a08a)
  ]⟩, 0xf8a15cd5f850⟩,
  ⟨⟨767, 34061, #v[
    (13, 0xd0910a691245b604), (13, 0x1804c46a48824144), (13, 0x10090c481c245c0c1),
    (13, 0x10385b00a20148561), (13, 0x1804c46a1a924144), (13, 0x182486240276a430),
    (12, 0x6848b241045b604), (13, 0x182601304c469141), (13, 0x18056d0a0280b4e4),
    (13, 0x18248b6920a22030), (13, 0x18056d0a5a924144), (13, 0x1821ab0b48a6a430)
  ]⟩, 0x354ec6d5f850⟩,
  ⟨⟨767, 38991, #v[
    (13, 0xb240f04413009889), (13, 0x1311700a42a68601), (13, 0x6804e14052169a08),
    (13, 0x6804e14b50169a08), (13, 0x8219a70c0c45b606), (13, 0x6804e14051009889),
    (13, 0x822c2a684d05848b), (13, 0x15b4d00a42a68601), (13, 0x982da70c16d33606),
    (13, 0x82342d33488240e4), (13, 0x15b5648208768601), (13, 0x1310c16a02a68601)
  ]⟩, 0xae10b7d5f850⟩,
  ⟨⟨783, 28725, #v[
    (14, 0x8609944340304860b), (13, 0x45c1105c03044086), (14, 0x244342b221a781826),
    (13, 0x45c1105c0304860b), (14, 0x2443426826076adab), (13, 0x45c121585a14060b),
    (14, 0x2443426820870ac26), (14, 0x244342682087099ab), (14, 0x244342b221aa6adab),
    (14, 0x2d511015c0f00a20a), (14, 0x8609944592044c086), (13, 0x430501585a14060b)
  ]⟩, 0x2f29c57e6a50⟩
]

private theorem depthFiveADMHPSubgroupColumns14Part59_checked :
    depthFiveADMHPSubgroupColumns14Part59.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns14Part59_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns14Part59 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns14Part59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
