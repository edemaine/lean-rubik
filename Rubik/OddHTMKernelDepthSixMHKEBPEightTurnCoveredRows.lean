module

public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart0
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart1
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart2
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart3
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart4
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart5
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart6
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart7
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart8
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart9
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart10
public import Rubik.OddHTMKernelDepthSixMHKEBPEightTurnCoverPart11

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def mhkebpEightTurnCoveredCorners : List (Fin 40320) := [3050, 3088, 24633, 172, 2339, 204, 4336, 1203, 8754, 4277, 124, 2954, 4417, 1441, 3641, 3880, 9736, 7925, 3846, 64, 1267, 1462, 3645, 1212, 3651, 3100, 3323, 3578, 2274, 4697, 2170, 3861, 4179, 3609, 1833, 2977, 343, 1324, 1445, 3055, 3245, 4681, 2982, 2202, 3768, 2412, 3591, 14598, 13461, 119, 395, 1880, 4207, 75, 386, 3658, 14593, 12737, 14299, 2191, 2883, 3409, 4334, 4347, 2219, 4945, 24493, 4045, 3834, 4339, 1817, 1820, 2903, 3604, 902, 1495, 6597, 1272, 1926, 2212, 8422, 470, 7884, 2200, 1004, 1033, 7159, 1917]

theorem mhkebpEightTurnCoveredCorners_card : mhkebpEightTurnCoveredCorners.toFinset.card = 88 := by
  decide +kernel

theorem mhkebpEightTurnCoveredCorners_sound (corner : Fin 40320)
    (member : corner ∈ mhkebpEightTurnCoveredCorners) :
    CosetRowSound depthSixMHKEBPPosition 20 corner physicalBits := by
  simp only [mhkebpEightTurnCoveredCorners, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mhkebpEightTurnRow3050_sound
  · exact mhkebpEightTurnRow3088_sound
  · exact mhkebpEightTurnRow24633_sound
  · exact mhkebpEightTurnRow172_sound
  · exact mhkebpEightTurnRow2339_sound
  · exact mhkebpEightTurnRow204_sound
  · exact mhkebpEightTurnRow4336_sound
  · exact mhkebpEightTurnRow1203_sound
  · exact mhkebpEightTurnRow8754_sound
  · exact mhkebpEightTurnRow4277_sound
  · exact mhkebpEightTurnRow124_sound
  · exact mhkebpEightTurnRow2954_sound
  · exact mhkebpEightTurnRow4417_sound
  · exact mhkebpEightTurnRow1441_sound
  · exact mhkebpEightTurnRow3641_sound
  · exact mhkebpEightTurnRow3880_sound
  · exact mhkebpEightTurnRow9736_sound
  · exact mhkebpEightTurnRow7925_sound
  · exact mhkebpEightTurnRow3846_sound
  · exact mhkebpEightTurnRow64_sound
  · exact mhkebpEightTurnRow1267_sound
  · exact mhkebpEightTurnRow1462_sound
  · exact mhkebpEightTurnRow3645_sound
  · exact mhkebpEightTurnRow1212_sound
  · exact mhkebpEightTurnRow3651_sound
  · exact mhkebpEightTurnRow3100_sound
  · exact mhkebpEightTurnRow3323_sound
  · exact mhkebpEightTurnRow3578_sound
  · exact mhkebpEightTurnRow2274_sound
  · exact mhkebpEightTurnRow4697_sound
  · exact mhkebpEightTurnRow2170_sound
  · exact mhkebpEightTurnRow3861_sound
  · exact mhkebpEightTurnRow4179_sound
  · exact mhkebpEightTurnRow3609_sound
  · exact mhkebpEightTurnRow1833_sound
  · exact mhkebpEightTurnRow2977_sound
  · exact mhkebpEightTurnRow343_sound
  · exact mhkebpEightTurnRow1324_sound
  · exact mhkebpEightTurnRow1445_sound
  · exact mhkebpEightTurnRow3055_sound
  · exact mhkebpEightTurnRow3245_sound
  · exact mhkebpEightTurnRow4681_sound
  · exact mhkebpEightTurnRow2982_sound
  · exact mhkebpEightTurnRow2202_sound
  · exact mhkebpEightTurnRow3768_sound
  · exact mhkebpEightTurnRow2412_sound
  · exact mhkebpEightTurnRow3591_sound
  · exact mhkebpEightTurnRow14598_sound
  · exact mhkebpEightTurnRow13461_sound
  · exact mhkebpEightTurnRow119_sound
  · exact mhkebpEightTurnRow395_sound
  · exact mhkebpEightTurnRow1880_sound
  · exact mhkebpEightTurnRow4207_sound
  · exact mhkebpEightTurnRow75_sound
  · exact mhkebpEightTurnRow386_sound
  · exact mhkebpEightTurnRow3658_sound
  · exact mhkebpEightTurnRow14593_sound
  · exact mhkebpEightTurnRow12737_sound
  · exact mhkebpEightTurnRow14299_sound
  · exact mhkebpEightTurnRow2191_sound
  · exact mhkebpEightTurnRow2883_sound
  · exact mhkebpEightTurnRow3409_sound
  · exact mhkebpEightTurnRow4334_sound
  · exact mhkebpEightTurnRow4347_sound
  · exact mhkebpEightTurnRow2219_sound
  · exact mhkebpEightTurnRow4945_sound
  · exact mhkebpEightTurnRow24493_sound
  · exact mhkebpEightTurnRow4045_sound
  · exact mhkebpEightTurnRow3834_sound
  · exact mhkebpEightTurnRow4339_sound
  · exact mhkebpEightTurnRow1817_sound
  · exact mhkebpEightTurnRow1820_sound
  · exact mhkebpEightTurnRow2903_sound
  · exact mhkebpEightTurnRow3604_sound
  · exact mhkebpEightTurnRow902_sound
  · exact mhkebpEightTurnRow1495_sound
  · exact mhkebpEightTurnRow6597_sound
  · exact mhkebpEightTurnRow1272_sound
  · exact mhkebpEightTurnRow1926_sound
  · exact mhkebpEightTurnRow2212_sound
  · exact mhkebpEightTurnRow8422_sound
  · exact mhkebpEightTurnRow470_sound
  · exact mhkebpEightTurnRow7884_sound
  · exact mhkebpEightTurnRow2200_sound
  · exact mhkebpEightTurnRow1004_sound
  · exact mhkebpEightTurnRow1033_sound
  · exact mhkebpEightTurnRow7159_sound
  · exact mhkebpEightTurnRow1917_sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
