module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_20 : List CosetSolutionWord := [
  ⟨(8127, 11541, 0), 11, 0x20286a42d405a9⟩,
  ⟨(8127, 11541, 1), 11, 0x2029225a443488⟩,
  ⟨(8127, 11541, 2), 11, 0x25a82202d4b488⟩,
  ⟨(8127, 11541, 4), 11, 0x20292202d405a9⟩,
  ⟨(8127, 11541, 6), 11, 0x20286a42d4b488⟩,
  ⟨(8127, 11541, 10), 11, 0x20286a201485a9⟩,
  ⟨(8127, 11939, 11), 11, 0x342b6a13009a06⟩,
  ⟨(8127, 20393, 3), 11, 0x4e9686048248b⟩,
  ⟨(8127, 20393, 4), 11, 0x56d0b490329a6⟩,
  ⟨(8127, 20393, 6), 11, 0x50a0c02d2208b⟩,
  ⟨(8127, 20393, 9), 11, 0x56d0b4904410a⟩,
  ⟨(8127, 20393, 10), 11, 0x4c1811a4404e9⟩,
  ⟨(8127, 26461, 4), 11, 0x4088234ca09206⟩,
  ⟨(8127, 26461, 9), 11, 0x4088235012350a⟩,
  ⟨(8127, 26461, 10), 11, 0x40898110d810e9⟩,
  ⟨(8176, 38642, 0), 11, 0x282b6910d80570⟩,
  ⟨(8176, 38642, 1), 11, 0x1c8b80521240d0⟩,
  ⟨(8176, 38642, 4), 11, 0x29a1405246a204⟩,
  ⟨(8176, 38642, 5), 11, 0x29a14050d0a604⟩,
  ⟨(8176, 38642, 6), 11, 0x1c860b52d80570⟩,
  ⟨(8176, 38642, 7), 11, 0x1c860b501240d0⟩,
  ⟨(8176, 38642, 10), 11, 0x29a14b5046a204⟩,
  ⟨(8176, 38642, 11), 11, 0x1e044c12d0a604⟩,
  ⟨(8243, 20422, 4), 11, 0x34286ae0154170⟩,
  ⟨(8243, 20422, 8), 11, 0x3429219a43c170⟩,
  ⟨(8243, 20422, 9), 11, 0x34286982d390d0⟩,
  ⟨(8268, 15551, 1), 11, 0x10d00a0246a9a6⟩,
  ⟨(8294, 16489, 0), 11, 0x1e043050d22027⟩,
  ⟨(8294, 16489, 5), 11, 0x1e04305248248a⟩,
  ⟨(8294, 16489, 7), 11, 0x29a15b5300a08a⟩,
  ⟨(8294, 16489, 9), 11, 0x1e045c12d22027⟩,
  ⟨(8294, 16489, 10), 11, 0x29a1311216a427⟩
]

private theorem aPrefixWords11_20_checked : aPrefixWords11_20.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_20_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_20 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_20_checked c

def aPrefixWords11_21 : List CosetSolutionWord := [
  ⟨(8351, 19586, 0), 11, 0x11503ac298208d⟩,
  ⟨(8351, 19586, 1), 11, 0x1109220282248d⟩,
  ⟨(8351, 19586, 2), 11, 0x10ed329a88208d⟩,
  ⟨(8351, 19586, 4), 10, 0x876a4282248d⟩,
  ⟨(8351, 19586, 5), 11, 0x115032a092248d⟩,
  ⟨(8351, 19586, 6), 10, 0x876a2092248d⟩,
  ⟨(8351, 19586, 7), 11, 0x11503ac282248d⟩,
  ⟨(8351, 19586, 8), 11, 0x1150490eb8208d⟩,
  ⟨(8351, 19586, 9), 10, 0x8a821a88208d⟩,
  ⟨(8351, 19586, 10), 11, 0x1109225a88208d⟩,
  ⟨(8351, 19586, 11), 10, 0x876a4298208d⟩,
  ⟨(8430, 8130, 4), 11, 0x29a7811614c101⟩,
  ⟨(8430, 26741, 0), 11, 0x3601311212410d⟩,
  ⟨(8430, 26741, 1), 11, 0x36013110d8112d⟩,
  ⟨(8430, 26741, 9), 11, 0x36015b52d8112d⟩,
  ⟨(8500, 20447, 0), 11, 0x260a81a0469130⟩,
  ⟨(8500, 20447, 1), 11, 0x20870983024110⟩,
  ⟨(8500, 20447, 3), 11, 0x20870ae0469130⟩,
  ⟨(8500, 20447, 10), 11, 0x26076ac3024110⟩,
  ⟨(8579, 22988, 6), 11, 0x22044913022a01⟩,
  ⟨(8579, 22988, 11), 11, 0x22044350d09e01⟩,
  ⟨(8610, 14760, 6), 11, 0x1da14917009a07⟩,
  ⟨(8610, 14760, 7), 11, 0x1da1490c16ae07⟩,
  ⟨(8610, 14760, 9), 11, 0x2a04484c482daa⟩,
  ⟨(8610, 14760, 10), 11, 0x2a04441616ae07⟩,
  ⟨(8639, 9346, 11), 11, 0x19a90b54468504⟩,
  ⟨(8658, 5213, 4), 11, 0x21a454121590f0⟩,
  ⟨(8658, 17762, 1), 11, 0x1e066adb00a5a1⟩,
  ⟨(8658, 17762, 2), 11, 0x29ab22c246a1a1⟩,
  ⟨(8658, 17762, 11), 11, 0x1e06698246a1a1⟩,
  ⟨(8677, 7580, 2), 11, 0x26018112d811a9⟩
]

private theorem aPrefixWords11_21_checked : aPrefixWords11_21.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_21_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_21 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_21_checked c

def aPrefixWords11_22 : List CosetSolutionWord := [
  ⟨(8763, 23823, 3), 11, 0x112d0ac245116d⟩,
  ⟨(8763, 38152, 4), 11, 0x52d090e922601⟩,
  ⟨(8763, 38152, 5), 11, 0x4ca2360622601⟩,
  ⟨(8763, 38152, 6), 11, 0x52d0910a82201⟩,
  ⟨(8774, 22597, 7), 11, 0x40268203050510⟩,
  ⟨(8774, 22597, 8), 11, 0x402b2220454130⟩,
  ⟨(8774, 22597, 9), 11, 0x4026825a13c130⟩,
  ⟨(8774, 22597, 11), 11, 0x402b2243050510⟩,
  ⟨(8782, 39934, 2), 11, 0x242722c8d0b4c1⟩,
  ⟨(8782, 39934, 6), 11, 0x242721a0469161⟩,
  ⟨(8782, 39934, 9), 11, 0x22076988d0b4c1⟩,
  ⟨(8782, 39934, 10), 11, 0x220a82e0469161⟩
]

private theorem aPrefixWords11_22_checked : aPrefixWords11_22.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_22_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_22 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_22_checked c

def aPrefixWords11_23 : List CosetSolutionWord := [
  ⟨(8853, 7492, 0), 11, 0x248d340cb0b609⟩,
  ⟨(8853, 7492, 1), 10, 0x124698246aa08⟩,
  ⟨(8853, 7492, 2), 11, 0x19502182a0b609⟩,
  ⟨(8853, 7492, 4), 11, 0x21a1311446c0eb⟩,
  ⟨(8853, 7492, 5), 11, 0x188a8110d81c2b⟩,
  ⟨(8853, 7492, 6), 11, 0x248d3a42a0b609⟩,
  ⟨(8853, 7492, 7), 10, 0x10d098870b609⟩,
  ⟨(8853, 7492, 8), 11, 0x21a13110968488⟩,
  ⟨(8853, 7492, 9), 10, 0x10d0ac2481e08⟩,
  ⟨(8853, 7492, 10), 11, 0x188a810c153609⟩,
  ⟨(8853, 7492, 11), 11, 0x21a13360132e08⟩,
  ⟨(8853, 25511, 6), 11, 0x208d82c8b23427⟩,
  ⟨(8853, 30390, 1), 11, 0x22016c14122da6⟩,
  ⟨(8853, 30390, 2), 11, 0x19b03848d0a08b⟩,
  ⟨(8853, 30390, 3), 11, 0x242d090ed819a6⟩,
  ⟨(8853, 30390, 4), 11, 0x2024804ed8188b⟩,
  ⟨(8853, 30390, 5), 11, 0x18243c08d825a6⟩,
  ⟨(8853, 30390, 9), 11, 0x18245342d8208b⟩,
  ⟨(8853, 30390, 10), 11, 0x242d0914d82c8b⟩,
  ⟨(8853, 30390, 11), 11, 0x2da1234e16a1a6⟩,
  ⟨(8853, 37373, 0), 10, 0x1b0435644c02d⟩,
  ⟨(8853, 37373, 1), 11, 0x3609221444c02d⟩,
  ⟨(8853, 37373, 5), 11, 0x3607584c44c02d⟩,
  ⟨(8853, 37373, 6), 10, 0x1b0434d04402d⟩,
  ⟨(8853, 37373, 9), 10, 0x1b0491704402d⟩,
  ⟨(8908, 9347, 8), 11, 0x40296c02d490c1⟩,
  ⟨(8913, 9346, 8), 10, 0x2014b6016a486⟩,
  ⟨(8913, 36678, 8), 11, 0x34e45b530485aa⟩,
  ⟨(8930, 26875, 9), 11, 0x29a82220180510⟩,
  ⟨(8950, 36562, 8), 10, 0x2b690e16a027⟩
]

private theorem aPrefixWords11_23_checked : aPrefixWords11_23.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_23_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_23 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_23_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
