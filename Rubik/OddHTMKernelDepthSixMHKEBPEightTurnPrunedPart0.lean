module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCover

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def mhkebpEightTurnRow4423Sources : List (CosetColumnSource 352 × Nat) := [
  (⟨0, 4423, 13, false, 1495⟩, 0x0),
  (⟨1, 34903, 8, false, 9286⟩, 0x0),
  (⟨2, 119, 0, true, 33⟩, 0x0),
  (⟨3, 30599, 2, false, 3767⟩, 0x0),
  (⟨4, 4423, 13, false, 1495⟩, 0x0),
  (⟨5, 30599, 2, false, 3767⟩, 0x0),
  (⟨6, 1422, 0, false, 1422⟩, 0x0),
  (⟨7, 29555, 13, true, 2747⟩, 0x0),
  (⟨10, 119, 0, true, 33⟩, 0x0),
  (⟨11, 33034, 6, false, 6932⟩, 0x0),
  (⟨12, 29800, 12, false, 6229⟩, 0x0),
  (⟨13, 20074, 5, false, 3767⟩, 0x0),
  (⟨14, 31240, 10, true, 6040⟩, 0x0),
  (⟨15, 34903, 8, false, 9286⟩, 0x0),
  (⟨16, 4423, 13, false, 1495⟩, 0x0),
  (⟨17, 119, 0, true, 33⟩, 0x0),
  (⟨18, 30599, 2, false, 3767⟩, 0x0),
  (⟨19, 34903, 8, false, 9286⟩, 0x0),
  (⟨20, 4423, 13, false, 1495⟩, 0x0),
  (⟨21, 119, 0, true, 33⟩, 0x0),
  (⟨22, 30599, 2, false, 3767⟩, 0x0),
  (⟨23, 838, 0, true, 754⟩, 0x0),
  (⟨24, 15149, 11, false, 1093⟩, 0x0),
  (⟨25, 25919, 11, false, 2361⟩, 0x0),
  (⟨26, 2270, 10, false, 1495⟩, 0x0),
  (⟨28, 15401, 11, false, 905⟩, 0x0),
  (⟨29, 25828, 11, false, 2604⟩, 0x0),
  (⟨31, 34903, 8, false, 9286⟩, 0x0),
  (⟨32, 1422, 0, false, 1422⟩, 0x0),
  (⟨33, 29555, 13, true, 2747⟩, 0x0),
  (⟨34, 20143, 3, false, 5217⟩, 0x0),
  (⟨35, 2200, 10, false, 1528⟩, 0x0),
  (⟨36, 32758, 15, false, 7124⟩, 0x0),
  (⟨38, 25828, 11, false, 2604⟩, 0x0),
  (⟨39, 31310, 6, false, 5217⟩, 0x0),
  (⟨49, 5244, 9, false, 1495⟩, 0x0),
  (⟨68, 119, 0, true, 33⟩, 0x0),
  (⟨69, 4423, 13, false, 1495⟩, 0x0),
  (⟨71, 119, 0, true, 33⟩, 0x0),
  (⟨72, 34903, 8, false, 9286⟩, 0x0),
  (⟨73, 30599, 2, false, 3767⟩, 0x0),
  (⟨76, 28070, 15, true, 7397⟩, 0x0),
  (⟨79, 4423, 13, false, 1495⟩, 0x0),
  (⟨80, 30599, 2, false, 3767⟩, 0x0),
  (⟨81, 119, 0, true, 33⟩, 0x0),
  (⟨82, 34903, 8, false, 9286⟩, 0x0),
  (⟨90, 25240, 2, false, 1828⟩, 0x0),
  (⟨92, 35200, 4, false, 6416⟩, 0x0),
  (⟨95, 15959, 9, false, 5996⟩, 0x0),
  (⟨96, 34834, 12, false, 5996⟩, 0x0),
  (⟨101, 28000, 1, false, 12928⟩, 0x0),
  (⟨111, 19481, 13, true, 1193⟩, 0x0),
  (⟨117, 17630, 15, false, 9286⟩, 0x0),
  (⟨118, 4354, 7, true, 33⟩, 0x0),
  (⟨122, 30508, 2, true, 1820⟩, 0x0),
  (⟨123, 26623, 8, true, 7397⟩, 0x0),
  (⟨127, 30599, 2, false, 3767⟩, 0x0),
  (⟨130, 20074, 5, false, 3767⟩, 0x0),
  (⟨132, 1422, 0, false, 1422⟩, 0x0),
  (⟨134, 20143, 3, false, 5217⟩, 0x0),
  (⟨140, 838, 0, true, 754⟩, 0x0),
  (⟨142, 25919, 11, false, 2361⟩, 0x0),
  (⟨144, 32758, 15, false, 7124⟩, 0x0),
  (⟨146, 25828, 11, false, 2604⟩, 0x0),
  (⟨156, 30599, 2, false, 3767⟩, 0x0),
  (⟨162, 20074, 5, false, 3767⟩, 0x0),
  (⟨166, 20143, 3, false, 5217⟩, 0x0),
  (⟨182, 34903, 8, false, 9286⟩, 0x0),
  (⟨185, 119, 0, true, 33⟩, 0x0),
  (⟨186, 34903, 8, false, 9286⟩, 0x0),
  (⟨200, 31678, 8, true, 6797⟩, 0x0),
  (⟨201, 2502, 0, true, 1182⟩, 0x0),
  (⟨202, 5031, 0, true, 923⟩, 0x0),
  (⟨268, 710, 11, false, 202⟩, 0x0),
  (⟨291, 119, 0, true, 33⟩, 0x0),
  (⟨93, 15822, 11, false, 918⟩, 0x6009),
  (⟨98, 32511, 7, true, 927⟩, 0x100000),
  (⟨114, 5031, 0, true, 923⟩, 0x480580),
  (⟨138, 30599, 2, false, 3767⟩, 0x10020)
]

theorem mhkebpEightTurnRow4423_checked : checkMHKEBPEightTurnCover 4423 mhkebpEightTurnRow4423Sources 75 = true := by
  decide +kernel

theorem mhkebpEightTurnRow4423_sound : CosetRowSound depthSixMHKEBPPosition 20 4423 physicalBits :=
  checkMHKEBPEightTurnCover_sound mhkebpEightTurnRow4423_checked

def mhkebpEightTurnRow4445Sources : List (CosetColumnSource 352 × Nat) := [
  (⟨0, 4445, 4, false, 344⟩, 0x0),
  (⟨1, 34709, 12, false, 6164⟩, 0x0),
  (⟨2, 413, 11, false, 157⟩, 0x0),
  (⟨3, 30635, 2, false, 1845⟩, 0x0),
  (⟨4, 4445, 4, false, 344⟩, 0x0),
  (⟨5, 30635, 2, false, 1845⟩, 0x0),
  (⟨6, 1298, 10, false, 175⟩, 0x0),
  (⟨7, 29663, 1, false, 5361⟩, 0x0),
  (⟨8, 19661, 8, true, 905⟩, 0x0),
  (⟨9, 2302, 5, true, 1422⟩, 0x0),
  (⟨10, 413, 11, false, 157⟩, 0x829040),
  (⟨11, 32990, 15, true, 5229⟩, 0x0),
  (⟨12, 29686, 14, false, 3569⟩, 0x0),
  (⟨13, 20030, 14, true, 6286⟩, 0x0),
  (⟨14, 31126, 1, true, 6307⟩, 0x0),
  (⟨15, 34709, 12, false, 6164⟩, 0x0),
  (⟨16, 4445, 4, false, 344⟩, 0x0),
  (⟨17, 413, 11, false, 157⟩, 0x0),
  (⟨18, 30635, 2, false, 1845⟩, 0x202),
  (⟨19, 34709, 12, false, 6164⟩, 0x0),
  (⟨20, 4445, 4, false, 344⟩, 0x0),
  (⟨21, 413, 11, false, 157⟩, 0x0),
  (⟨22, 30635, 2, false, 1845⟩, 0x0),
  (⟨23, 1276, 4, true, 184⟩, 0x0),
  (⟨25, 25657, 4, true, 1945⟩, 0x240810),
  (⟨27, 32920, 6, false, 11609⟩, 0x0),
  (⟨28, 15522, 11, false, 1106⟩, 0x0),
  (⟨29, 25791, 11, false, 2747⟩, 0x0),
  (⟨30, 31354, 15, true, 7124⟩, 0x0),
  (⟨31, 34709, 12, false, 6164⟩, 0x0),
  (⟨32, 1298, 10, false, 175⟩, 0x0),
  (⟨33, 29663, 1, false, 5361⟩, 0x0),
  (⟨34, 19661, 8, true, 905⟩, 0x0),
  (⟨35, 2302, 5, true, 1422⟩, 0x0),
  (⟨36, 32920, 6, false, 11609⟩, 0x0),
  (⟨37, 15522, 11, false, 1106⟩, 0x0),
  (⟨48, 22640, 6, true, 1263⟩, 0x0),
  (⟨53, 11792, 9, true, 905⟩, 0x0),
  (⟨61, 11792, 9, true, 905⟩, 0x0),
  (⟨67, 413, 11, false, 157⟩, 0x0),
  (⟨68, 413, 11, false, 157⟩, 0x0),
  (⟨69, 4445, 4, false, 344⟩, 0x0),
  (⟨71, 413, 11, false, 157⟩, 0x0),
  (⟨72, 34709, 12, false, 6164⟩, 0x0),
  (⟨75, 26510, 15, false, 5385⟩, 0x0),
  (⟨78, 413, 11, false, 157⟩, 0x0),
  (⟨79, 4445, 4, false, 344⟩, 0x0),
  (⟨82, 34709, 12, false, 6164⟩, 0x0),
  (⟨85, 2751, 10, false, 927⟩, 0x0),
  (⟨88, 26510, 15, false, 5385⟩, 0x0),
  (⟨90, 25342, 5, true, 918⟩, 0x0),
  (⟨93, 15698, 11, false, 1314⟩, 0x0),
  (⟨95, 16253, 4, true, 1259⟩, 0x0),
  (⟨97, 1122, 0, false, 1122⟩, 0x0),
  (⟨98, 32524, 13, false, 5356⟩, 0x0),
  (⟨101, 27598, 14, true, 1355⟩, 0x0),
  (⟨108, 30702, 2, false, 3020⟩, 0x0),
  (⟨124, 413, 11, false, 157⟩, 0x0),
  (⟨128, 32990, 15, true, 5229⟩, 0x0),
  (⟨135, 2302, 5, true, 1422⟩, 0x0),
  (⟨138, 30635, 2, false, 1845⟩, 0x0),
  (⟨141, 15551, 11, false, 873⟩, 0x0),
  (⟨155, 30635, 2, false, 1845⟩, 0x0),
  (⟨167, 2302, 5, true, 1422⟩, 0x0),
  (⟨178, 4445, 4, false, 344⟩, 0x0),
  (⟨179, 413, 11, false, 157⟩, 0x0),
  (⟨182, 34709, 12, false, 6164⟩, 0x0),
  (⟨184, 4445, 4, false, 344⟩, 0x0),
  (⟨185, 413, 11, false, 157⟩, 0x0),
  (⟨188, 30635, 2, false, 1845⟩, 0x0),
  (⟨189, 34709, 12, false, 6164⟩, 0x0),
  (⟨195, 413, 11, false, 157⟩, 0x0),
  (⟨205, 25367, 11, false, 2577⟩, 0x0),
  (⟨224, 19843, 5, true, 9747⟩, 0x0),
  (⟨226, 456, 4, false, 25⟩, 0x0),
  (⟨232, 1122, 0, false, 1122⟩, 0x0),
  (⟨240, 4445, 4, false, 344⟩, 0x0),
  (⟨267, 2751, 10, false, 927⟩, 0x0),
  (⟨283, 27598, 14, true, 1355⟩, 0x0),
  (⟨145, 15522, 11, false, 1106⟩, 0x4)
]

theorem mhkebpEightTurnRow4445_checked : checkMHKEBPEightTurnCover 4445 mhkebpEightTurnRow4445Sources 79 = true := by
  decide +kernel

theorem mhkebpEightTurnRow4445_sound : CosetRowSound depthSixMHKEBPPosition 20 4445 physicalBits :=
  checkMHKEBPEightTurnCover_sound mhkebpEightTurnRow4445_checked

def mhkebpEightTurnPrunedCorners0 : List (Fin 40320) := [4423, 4445]

theorem mhkebpEightTurnPrunedCorners0_sound (corner : Fin 40320) (member : corner ∈ mhkebpEightTurnPrunedCorners0) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  simp only [mhkebpEightTurnPrunedCorners0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact mhkebpEightTurnRow4423_sound
  · exact mhkebpEightTurnRow4445_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
