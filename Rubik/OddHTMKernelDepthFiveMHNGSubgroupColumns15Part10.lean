module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHNGSubgroupColumns15Part10 : List SubgroupSolutionColumn := [
  ⟨⟨1451, 19, #v[
    (15, 0x1da86982a811a822207), (15, 0x1e08229a182c8b0a60a), (15, 0x1da869827686096a607),
    (15, 0x1da869827686080a1aa), (15, 0x1da86ae070c0890a1aa), (15, 0x1da9219aa0c0890a1aa),
    (15, 0x1da86ae070c088825aa), (15, 0x1da86ae0a2342922207), (15, 0x20266854d0a0260a206),
    (15, 0x1da922c2a811a822207), (15, 0x1da9219a72342922207), (15, 0x1da9219a7234286a607)
  ]⟩, 0xd2f688d3d298⟩,
  ⟨⟨1451, 125, #v[
    (15, 0x19a1684c141170490c1), (15, 0x19a1684c1410c1410c1), (15, 0x19a1684c14c0cd44161),
    (15, 0x19a168570434d0490c1), (15, 0x1e0982890241214c170), (15, 0x19a16856d4b5704b4c4),
    (15, 0x1e08229a469130490d0), (15, 0x19a1684c14c161410c1), (15, 0x29a80aa01805014c170),
    (15, 0x19a1684c1410c14c161), (15, 0x1e098289024121410d0), (15, 0x19a1684c14c1614c161)
  ]⟩, 0xd7c4c8d3d298⟩,
  ⟨⟨1451, 5734, #v[
    (15, 0x5a70adaa0ac8b810cd), (15, 0x5a70988a6ae0b0c16d), (15, 0x5a9805045b4ed09a07),
    (15, 0x5a70adaa09a0b0c16d), (15, 0x5a70adaa0ac860c16d), (15, 0x5a7098878188b810cd),
    (15, 0x5a70ada7219a6810cd), (15, 0x5a70a42a6a1a6810cd), (15, 0x5a70a2072208b810cd),
    (15, 0x5a70988782da6810cd), (15, 0x5aa221a70a5a6810cd), (15, 0x5a709887818860c16d)
  ]⟩, 0xae2dc1d3d298⟩,
  ⟨⟨1451, 10200, #v[
    (15, 0x10c1440c15b54182c26), (15, 0x10c1440c13114d0adab), (15, 0x10c14417033541819ab),
    (15, 0x21a76853058510221a8), (15, 0x10c144170584ed0adab), (15, 0x10c148561310f021826),
    (15, 0x1170410d033541819ab), (15, 0x248a0c10d341046a5a8), (15, 0x1170410d03354182c26),
    (15, 0x1170411645c0e182c26), (15, 0x21a7685303352d0a429), (15, 0x10c1440c1310f021826)
  ]⟩, 0xfac0cad3d298⟩,
  ⟨⟨1451, 11167, #v[
    (15, 0x10ed41170219ab24150), (15, 0x5a90ac8609da90920a), (15, 0x5a90ac886a88b0920a),
    (15, 0x10ed4c16182dab24150), (15, 0x5a882da681c28091a7), (15, 0x5a88188869c2b091a7),
    (15, 0x5a90ac8921da60920a), (15, 0x5a882da6828880920a), (15, 0x5a88188921da60920a),
    (15, 0x5a90ac8869c2b091a7), (15, 0x5a8818886a88b0920a), (15, 0x5a88188609da90920a)
  ]⟩, 0xde1742d3d298⟩,
  ⟨⟨1451, 11650, #v[
    (15, 0x40270a1a60a20122e07), (15, 0x1e08685414410d0a5a1), (15, 0x34c1411018060a221aa),
    (15, 0x1e09234f04c10d0a5a1), (15, 0x3570435218060a221aa), (15, 0x29a8810e14410d0a5a1),
    (15, 0x40270a4866a5a122daa), (15, 0x1e08684e44912d0a5a1), (15, 0x29a8810e1485046a1a1),
    (15, 0x1e0868541441246a1a1), (15, 0x1e09234f04112d0a5a1), (15, 0x1e0868541485046a1a1)
  ]⟩, 0x9bd05ad3d298⟩,
  ⟨⟨1451, 20548, #v[
    (15, 0x1dab219aa2356d5b4e4), (15, 0x1da68188a810d05c144), (15, 0x1dab22c278116434144),
    (15, 0x1da682daa234c434144), (15, 0x1dab219aa234c434144), (15, 0x1da681887684cd5b4e4),
    (15, 0x208821889218276a024), (15, 0x2088218886a02a6ac24), (15, 0x1da68188768561334e4),
    (15, 0x1dab219a70c0c1334e4), (15, 0x1da682daa2356d5b4e4), (15, 0x20882188869a070a424)
  ]⟩, 0x5bb14cd3d298⟩,
  ⟨⟨1451, 20634, #v[
    (14, 0x1a86ac26228305c0e4), (14, 0x1a8699a681e04340e4), (14, 0x1a8699ab228305c0e4),
    (14, 0x1a86ac2621c8d5b544), (15, 0x19a881826240e1584c1), (14, 0x1a922dab21c8d5b544),
    (15, 0x19a88208a2182d484c1), (15, 0x19a8818896a02781104), (15, 0x19a8826076ac9043561),
    (14, 0x1a8699ab21c8d5b544), (14, 0x1a922dab228305c0e4), (14, 0x1a922da681e04340e4)
  ]⟩, 0x193f4cd3d298⟩
]

private theorem depthFiveMHNGSubgroupColumns15Part10_checked :
    depthFiveMHNGSubgroupColumns15Part10.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveMHNGSubgroupColumns15Part10_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveMHNGSubgroupColumns15Part10 c) :=
  savedSubgroupSolutionColumns_sound depthFiveMHNGSubgroupColumns15Part10_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
