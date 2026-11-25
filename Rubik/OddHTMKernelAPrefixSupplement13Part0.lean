module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords13_0 : List CosetSolutionWord := [
  ⟨(1054, 28786, 4), 13, 0x60b4cd5112d0ac28⟩,
  ⟨(3184, 1442, 2), 13, 0x66ae01384c431130⟩,
  ⟨(3184, 1442, 5), 13, 0x66982d3b4d034110⟩,
  ⟨(3184, 1442, 9), 13, 0x10310c181da60ac28⟩,
  ⟨(4569, 24409, 9), 13, 0x6819446a60b2242a⟩,
  ⟨(5443, 5895, 1), 13, 0xd591616aa0b0ae08⟩,
  ⟨(5443, 5895, 2), 13, 0xb819a1504d05c130⟩,
  ⟨(5443, 5895, 6), 13, 0x60988d5357030510⟩,
  ⟨(5443, 5895, 11), 13, 0x60ada1504d05c130⟩,
  ⟨(6210, 5882, 2), 13, 0xb098248260b22daa⟩,
  ⟨(6210, 5882, 7), 13, 0x6699b00a42b81a07⟩,
  ⟨(6210, 5882, 9), 13, 0x66ac248260681a07⟩,
  ⟨(14896, 10098, 0), 13, 0x60ada1505645910d⟩,
  ⟨(14896, 10098, 1), 13, 0x60988d3c16d3110d⟩,
  ⟨(14896, 10098, 3), 13, 0x60988d534c13352d⟩,
  ⟨(14896, 10098, 4), 13, 0xd340c4829ab22da8⟩,
  ⟨(14896, 10098, 6), 13, 0x60ada1391613352d⟩,
  ⟨(14896, 10098, 7), 13, 0xb819a1505645910d⟩,
  ⟨(14896, 10098, 8), 13, 0x60ada1390cd5b52d⟩,
  ⟨(14896, 10098, 10), 13, 0xd340c481e066ac29⟩,
  ⟨(14896, 10098, 11), 13, 0xb819a1391613352d⟩,
  ⟨(20455, 20474, 1), 13, 0x8698876a0890c10d⟩,
  ⟨(20455, 20474, 2), 13, 0x8698876a6080c10d⟩,
  ⟨(20455, 20474, 4), 13, 0x86a48781a080c10d⟩,
  ⟨(20455, 20474, 6), 13, 0x86a1aa0ae080c10d⟩,
  ⟨(20455, 20474, 7), 13, 0x86a48782c888112d⟩,
  ⟨(20455, 20474, 8), 13, 0x86ada70a4890c10d⟩,
  ⟨(20455, 20474, 9), 13, 0x8698876a0888112d⟩,
  ⟨(20455, 20474, 10), 13, 0x86adaa222080c10d⟩,
  ⟨(20455, 20474, 11), 13, 0x86a1a7218890c10d⟩,
  ⟨(21210, 9531, 9), 13, 0x6240d05053022c88⟩
]

private theorem aPrefixWords13_0_checked : aPrefixWords13_0.all (CosetSolutionWord.check [] 13) = true := by
  decide +kernel

theorem aPrefixWords13_0_sound (c : Fin 40320) :
    RowSound 13 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords13_0 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords13_0_checked c

def aPrefixWords13_1 : List CosetSolutionWord := [
  ⟨(23337, 19862, 3), 13, 0x8218876a4298050d⟩,
  ⟨(23337, 19862, 5), 13, 0x98260a21a092412d⟩,
  ⟨(23337, 19862, 7), 13, 0x8221aa0ac298050d⟩,
  ⟨(23337, 19862, 9), 13, 0x8221a721a092412d⟩,
  ⟨(23337, 19862, 10), 13, 0x981a07220298050d⟩,
  ⟨(23337, 19862, 11), 13, 0x822487818298050d⟩,
  ⟨(23339, 126, 9), 13, 0x6534f009a0a810cd⟩,
  ⟨(29354, 34174, 1), 13, 0x82188a821a90b504⟩,
  ⟨(29354, 34174, 6), 13, 0x8221aa099a880524⟩,
  ⟨(29354, 34174, 7), 13, 0x8221a722c880b504⟩,
  ⟨(29354, 34174, 10), 13, 0x8218876a42980524⟩,
  ⟨(29370, 16698, 2), 13, 0x6099b02208b21a07⟩,
  ⟨(29370, 16698, 4), 13, 0xb818246a1ab6adaa⟩,
  ⟨(29370, 16698, 7), 13, 0x60ac246a1a621a07⟩,
  ⟨(30128, 23635, 1), 13, 0x66ae01510c15c121⟩,
  ⟨(30128, 23635, 2), 13, 0x66982d3b4d034121⟩,
  ⟨(30128, 23635, 3), 13, 0xb0ac903c16130501⟩,
  ⟨(30128, 23635, 4), 13, 0x66982d5416130501⟩,
  ⟨(30128, 23635, 5), 13, 0x66982d540cd58501⟩,
  ⟨(30128, 23635, 9), 13, 0x10310c181da60ac29⟩,
  ⟨(30128, 23635, 11), 13, 0x66982d541615c121⟩,
  ⟨(33188, 32862, 9), 13, 0x6819446a60b22427⟩,
  ⟨(33883, 28042, 0), 13, 0xb0ac903c0cd33524⟩,
  ⟨(33883, 28042, 4), 13, 0x66ae015117059104⟩,
  ⟨(33883, 28042, 5), 13, 0x66982d3b4d059104⟩,
  ⟨(33883, 28042, 8), 13, 0x66982d3b5645b524⟩,
  ⟨(33883, 28042, 9), 13, 0x66982d3b56431104⟩,
  ⟨(33883, 28042, 11), 13, 0x66ae01384c431104⟩,
  ⟨(34583, 10094, 3), 13, 0xa82c2b229a86a1a6⟩
]

private theorem aPrefixWords13_1_checked : aPrefixWords13_1.all (CosetSolutionWord.check [] 13) = true := by
  decide +kernel

theorem aPrefixWords13_1_sound (c : Fin 40320) :
    RowSound 13 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords13_1 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords13_1_checked c

def aPrefixWords13_2 : List CosetSolutionWord := [
  ⟨(35458, 39278, 1), 13, 0xd5916169dab22da9⟩,
  ⟨(35458, 39278, 2), 13, 0x60ada15056434104⟩,
  ⟨(35458, 39278, 3), 13, 0xd3416d21c8b82c88⟩,
  ⟨(35458, 39278, 4), 13, 0xb82c30540c459124⟩,
  ⟨(35458, 39278, 6), 13, 0x60ada1504d05c104⟩,
  ⟨(35458, 39278, 10), 13, 0x60988d3c0c434104⟩,
  ⟨(35458, 39278, 11), 13, 0xb819a1504d05c104⟩,
  ⟨(35467, 9564, 3), 13, 0x6819a75c0cd404e4⟩,
  ⟨(35467, 9564, 9), 13, 0x6819a75c161484e4⟩,
  ⟨(37293, 121, 9), 13, 0x681da14354d2194d⟩,
  ⟨(37671, 11663, 1), 13, 0x86982a6a5a668561⟩,
  ⟨(37671, 11663, 2), 13, 0x86a42a82c260c0c1⟩,
  ⟨(37671, 11663, 3), 13, 0x9219aa221ab0c0c1⟩,
  ⟨(37671, 11663, 4), 13, 0x86982a6a0260c0c1⟩,
  ⟨(37671, 11663, 6), 13, 0x9220276ac8b68561⟩,
  ⟨(37671, 11663, 7), 13, 0x86ae07221ab0c0c1⟩,
  ⟨(37671, 11663, 8), 13, 0x86982a6a5ab0c0c1⟩,
  ⟨(37671, 11663, 9), 13, 0x86a2070988b68561⟩,
  ⟨(37671, 11663, 10), 13, 0x9219aa221a668561⟩,
  ⟨(37671, 11663, 11), 13, 0x8698278208b68561⟩,
  ⟨(37671, 15972, 2), 13, 0x66ac876a4280b504⟩,
  ⟨(37671, 15972, 4), 13, 0x66a087818280b504⟩,
  ⟨(37671, 15972, 8), 13, 0x66a08782e090b504⟩
]

private theorem aPrefixWords13_2_checked : aPrefixWords13_2.all (CosetSolutionWord.check [] 13) = true := by
  decide +kernel

theorem aPrefixWords13_2_sound (c : Fin 40320) :
    RowSound 13 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords13_2 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords13_2_checked c

def aPrefixWords13_3 : List CosetSolutionWord := [
  ⟨(39010, 16691, 0), 13, 0x10310c182a0b69888⟩,
  ⟨(39010, 16691, 1), 13, 0x1031170228866ada9⟩,
  ⟨(39010, 16691, 2), 13, 0x105b4d0228866ada9⟩,
  ⟨(39010, 16691, 5), 13, 0x66982d540cd3350d⟩,
  ⟨(39010, 16691, 6), 13, 0x66ae013856d5852d⟩,
  ⟨(39010, 16691, 7), 13, 0x66ae013856d3350d⟩,
  ⟨(39010, 16691, 8), 13, 0xb0ac90535645b50d⟩,
  ⟨(39010, 16691, 9), 13, 0x66982d3b5645b50d⟩,
  ⟨(39010, 16691, 10), 13, 0x10310c181da6099a9⟩,
  ⟨(39010, 16691, 11), 13, 0x66ae01384c45b50d⟩,
  ⟨(39019, 852, 4), 13, 0x6819446a606825aa⟩
]

private theorem aPrefixWords13_3_checked : aPrefixWords13_3.all (CosetSolutionWord.check [] 13) = true := by
  decide +kernel

theorem aPrefixWords13_3_sound (c : Fin 40320) :
    RowSound 13 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords13_3 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords13_3_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
