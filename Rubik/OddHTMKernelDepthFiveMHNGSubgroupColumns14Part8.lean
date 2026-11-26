module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns14Part8 : List SubgroupSolutionColumn := [
  ⟨⟨63, 1454, #v[
    (13, 0x882c8b8202d4350d), (13, 0x90ae066a0904852d), (14, 0xf04c086225a622c86),
    (14, 0xca6ac26222014b50d), (13, 0x9098262242d4350d), (14, 0xca6ac2b6a6014052d),
    (13, 0x909826222014b50d), (13, 0x881a066a6014052d), (13, 0x881a066a0904852d),
    (14, 0x11034161492065350d), (13, 0x881a0b0a4904852d), (13, 0x882c860a4904852d)
  ]⟩, 0xf662987e6a88⟩,
  ⟨⟨63, 17923, #v[
    (13, 0x4341045120882204), (14, 0x26684c14416130608), (13, 0x434104385a922604),
    (14, 0x86820870b4ca82204), (13, 0x45910d5348822604), (13, 0x4341303b48982204),
    (14, 0x2b0c0d0410c130608), (14, 0x26684c1440cd58608), (14, 0x26684c14856d58608),
    (14, 0x8b219503b48822604), (14, 0x2b0c164434d034089), (13, 0x4341303b48822604)
  ]⟩, 0xc2a3e37e6a88⟩,
  ⟨⟨68, 4741, #v[
    (12, 0x3c16d511303b426), (12, 0x3c0c481da86a826), (12, 0x3c1243c0c4511ab),
    (12, 0x3c0c481da622a08), (12, 0x3c0c43b524511ab), (12, 0x3c0c43b50d53426),
    (12, 0x3c0c481dab6a889), (12, 0x3c0c454121391ab), (12, 0x3c16d3852d53426),
    (12, 0x3c124534c1391ab), (12, 0x3c16d21c2809dab), (12, 0x3c0c481da9229ab)
  ]⟩, 0x85e5788f7a88⟩,
  ⟨⟨68, 37747, #v[
    (14, 0xcd385304920a8260b), (14, 0x1013b4c44b4870a20b), (14, 0xcd385044b4870a20b),
    (14, 0xcd511014c02722486), (14, 0xcd38504405a782086), (14, 0xcd385304920a82086),
    (14, 0xcd5112d485a782086), (14, 0xcd385304348a22486), (14, 0xcd385044b48a22486),
    (14, 0xcd511014120a82086), (14, 0xcd38504405a78260b), (14, 0xcd5112d485a78260b)
  ]⟩, 0xc98a678f7a88⟩
]

private theorem depthFiveMHNGSubgroupColumns14Part8_checked :
    depthFiveMHNGSubgroupColumns14Part8.all (SubgroupSolutionColumn.check 14) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns14Part8_sound : ∀ c, RawColumnSound 14 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns14Part8 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns14Part8_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
