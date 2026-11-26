module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns15Part59 : List SubgroupSolutionColumn := [
  ⟨⟨5199, 6623, #v[
    (15, 0x52d30607812043352d), (15, 0x50133427234305b52d), (15, 0x50d8116d0a9a13110d),
    (15, 0x182622e092208d82daa), (15, 0x2da6219a9825a121a07), (15, 0x182622e086a48d82daa),
    (15, 0x5014c027691300912d), (15, 0x50133427234303110d), (15, 0x5014348d2282d4110d),
    (15, 0x52d44027691300912d), (15, 0x5a60a4872357009121), (15, 0x5014120a241216c10d)
  ]⟩, 0xd67419bd68c1⟩,
  ⟨⟨5199, 15972, #v[
    (14, 0xc46ae070a5a138609), (14, 0x10169da4434e45b486), (14, 0xc4698276a1a138609),
    (14, 0xc46a1aa22c3054088), (15, 0x188d30550329a138609), (14, 0x12d21c904c1445b486),
    (14, 0x12d21c903414143486), (14, 0xc4698276a43054088), (14, 0xc46a1a70ac3053428),
    (14, 0x10169da4310ed4120b), (14, 0x10169da45b4e143486), (14, 0xc46a1a7099a138609)
  ]⟩, 0xf2e213bd68c1⟩,
  ⟨⟨5199, 16569, #v[
    (14, 0x1a4821a88114d2242b), (14, 0x2080ada43b42682c90), (14, 0x20969a015342682c90),
    (14, 0x161334e13402443430), (14, 0xcd31150311b04b430), (15, 0x530334e14120154110),
    (14, 0xcd43541411b04b430), (14, 0x1a4821a88114d22206), (14, 0xcd310ed5c02443430),
    (14, 0xcd435414c02443430), (15, 0x504304f04349051130), (14, 0x16140550491b04b430)
  ]⟩, 0x9f5283bd68c1⟩
]

private theorem depthFiveADMHPSubgroupColumns15Part59_checked :
    depthFiveADMHPSubgroupColumns15Part59.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns15Part59_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns15Part59 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns15Part59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
