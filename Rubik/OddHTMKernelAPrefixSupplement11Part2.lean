module

public import Rubik.OddHTMKernelPhaseWordsToLanes
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixWords11_8 : List CosetSolutionWord := [
  ⟨(3650, 3521, 1), 11, 0x20270b60b6ac90⟩,
  ⟨(3650, 3521, 2), 11, 0x202a2360609890⟩,
  ⟨(3650, 19908, 6), 11, 0x486684896982d⟩,
  ⟨(3650, 28260, 6), 11, 0x4866848924124⟩,
  ⟨(3666, 19437, 3), 11, 0x1a014360132e0b⟩,
  ⟨(3666, 22534, 4), 11, 0x360b225a7491a1⟩,
  ⟨(3666, 22534, 5), 11, 0x3606821a7491a1⟩,
  ⟨(3666, 22534, 6), 11, 0x360748504311a1⟩,
  ⟨(3666, 22534, 7), 11, 0x360b21d70591a1⟩,
  ⟨(3666, 22534, 9), 11, 0x360748530591a1⟩,
  ⟨(3666, 22534, 10), 11, 0x360681950591a1⟩,
  ⟨(3666, 25433, 0), 11, 0x24243b60169a09⟩,
  ⟨(3666, 25433, 2), 11, 0x18246854d82028⟩,
  ⟨(3666, 25433, 3), 11, 0x2c30090ed82209⟩,
  ⟨(3666, 25433, 5), 11, 0x1824684ed82609⟩,
  ⟨(3666, 25433, 6), 11, 0x20243b48d82e09⟩,
  ⟨(3666, 25433, 7), 11, 0x19a16c0e122028⟩,
  ⟨(3666, 25433, 9), 11, 0x20243b48d81828⟩,
  ⟨(3666, 25433, 10), 11, 0x19a16c14122609⟩,
  ⟨(3666, 25433, 11), 11, 0x25a1234e181a09⟩,
  ⟨(3690, 911, 0), 11, 0x19a7826016850d⟩,
  ⟨(3814, 3117, 2), 11, 0x1da8825b00982d⟩,
  ⟨(3814, 3117, 10), 11, 0x2a086a0246ac2d⟩,
  ⟨(3814, 3117, 11), 11, 0x1da90a4246ac2d⟩,
  ⟨(3858, 9279, 5), 11, 0x1c28691613b606⟩,
  ⟨(3858, 9279, 10), 11, 0x1c286912d82828⟩
]

private theorem aPrefixWords11_8_checked : aPrefixWords11_8.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_8_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_8 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_8_checked c

def aPrefixWords11_9 : List CosetSolutionWord := [
  ⟨(3907, 26370, 1), 11, 0x504699646988b⟩,
  ⟨(3907, 26370, 2), 11, 0x5302197022c8b⟩,
  ⟨(3907, 26370, 7), 11, 0x504699646ada6⟩,
  ⟨(3907, 35859, 1), 11, 0x1da458530491a7⟩,
  ⟨(3907, 35859, 2), 11, 0x2a01341244060a⟩,
  ⟨(3907, 35859, 3), 11, 0x1da433510491a7⟩,
  ⟨(3907, 35859, 4), 11, 0x1da433521411a7⟩,
  ⟨(3907, 35859, 6), 11, 0x2a015912d4860a⟩,
  ⟨(3907, 35859, 8), 11, 0x1da4585044060a⟩,
  ⟨(4018, 22629, 1), 11, 0x1e014c16d5c087⟩,
  ⟨(4018, 22629, 2), 11, 0x1e01410cd5c087⟩,
  ⟨(4018, 26847, 4), 11, 0x4d02196d0a029⟩,
  ⟨(4018, 26847, 11), 11, 0x4cd0a8303ac29⟩,
  ⟨(4027, 12273, 4), 11, 0x4c1340eb21826⟩,
  ⟨(4045, 34540, 1), 11, 0x1c282283021826⟩,
  ⟨(4045, 34540, 3), 11, 0x1c29829a1819ab⟩,
  ⟨(4045, 34540, 11), 11, 0x288969da1819ab⟩,
  ⟨(4152, 18493, 1), 11, 0x10f03a48b82e01⟩,
  ⟨(4152, 18493, 2), 11, 0x114d3416142a01⟩,
  ⟨(4152, 18493, 6), 11, 0x10f0584e982e01⟩,
  ⟨(4152, 18493, 9), 11, 0x10cb2182621a01⟩,
  ⟨(4201, 12007, 2), 11, 0x34f03c02821888⟩,
  ⟨(4201, 12007, 3), 11, 0x354d5402822da9⟩,
  ⟨(4201, 12007, 4), 11, 0x34f053489699a9⟩,
  ⟨(4201, 12007, 7), 11, 0x354d5402821888⟩,
  ⟨(4201, 12007, 9), 11, 0x354d3b489699a9⟩,
  ⟨(4201, 12007, 10), 11, 0x34f03c02982c88⟩,
  ⟨(4201, 12007, 11), 11, 0x34f03c02822da9⟩,
  ⟨(4309, 14495, 9), 11, 0x11a782e086a030⟩,
  ⟨(4333, 9738, 3), 11, 0x1e080a48d0c0d0⟩,
  ⟨(4333, 9738, 7), 11, 0x29a82220468570⟩
]

private theorem aPrefixWords11_9_checked : aPrefixWords11_9.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_9_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_9 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_9_checked c

def aPrefixWords11_10 : List CosetSolutionWord := [
  ⟨(4346, 9776, 0), 10, 0x1b04c0c4491a1⟩,
  ⟨(4346, 9776, 6), 11, 0x360650564491a1⟩,
  ⟨(4346, 9776, 7), 11, 0x360822150411a1⟩,
  ⟨(4346, 9776, 9), 11, 0x3606504d0411a1⟩,
  ⟨(4346, 9776, 10), 11, 0x360821d24491a1⟩,
  ⟨(4346, 34437, 3), 11, 0x26015b60142608⟩,
  ⟨(4346, 34437, 10), 10, 0x1048188a0b609⟩,
  ⟨(4433, 10566, 7), 11, 0x29b022c2b8188a⟩,
  ⟨(4433, 10566, 8), 11, 0x1db00ac8622c27⟩,
  ⟨(4433, 10566, 9), 11, 0x1db00ac8b69827⟩,
  ⟨(4433, 10566, 10), 11, 0x1db009a0b22c27⟩,
  ⟨(4433, 10566, 11), 11, 0x1db009a068188a⟩,
  ⟨(4433, 11287, 8), 11, 0x2c2d3110123430⟩,
  ⟨(4433, 12805, 0), 11, 0x4880c0f022c2b⟩,
  ⟨(4433, 12805, 2), 11, 0x4880c14d09a06⟩,
  ⟨(4433, 12805, 8), 11, 0x489685446982b⟩,
  ⟨(4433, 12828, 6), 11, 0x214d811103a424⟩,
  ⟨(4496, 761, 1), 11, 0x342d441646ac90⟩,
  ⟨(4598, 3375, 1), 11, 0x11b05912d58604⟩,
  ⟨(4598, 3375, 7), 11, 0x11b05910130604⟩,
  ⟨(4603, 7801, 4), 11, 0x4cd090eb8182d⟩
]

private theorem aPrefixWords11_10_checked : aPrefixWords11_10.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_10_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_10 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_10_checked c

def aPrefixWords11_11 : List CosetSolutionWord := [
  ⟨(4613, 20954, 0), 11, 0x1e012182b22e01⟩,
  ⟨(4613, 20954, 1), 11, 0x19a4492013b524⟩,
  ⟨(4613, 20954, 3), 11, 0x1e0122e0b69a01⟩,
  ⟨(4613, 20954, 4), 11, 0x1c9022c8b82c2d⟩,
  ⟨(4613, 20954, 5), 11, 0x1e0122e0622e01⟩,
  ⟨(4613, 20954, 8), 11, 0x19a44349051104⟩,
  ⟨(4613, 20954, 9), 11, 0x2c2d4b49051104⟩,
  ⟨(4613, 20954, 10), 11, 0x282d099ab2182d⟩,
  ⟨(4613, 32194, 6), 11, 0x48782da60ae04⟩,
  ⟨(4613, 32194, 7), 11, 0x48a6982681a04⟩,
  ⟨(4613, 32194, 8), 11, 0x48782dab81a04⟩,
  ⟨(4613, 32194, 11), 11, 0x4878188b0ae04⟩,
  ⟨(4613, 33987, 0), 11, 0x1e0b09886805b0⟩,
  ⟨(4613, 33987, 1), 11, 0x1c30099ab2182d⟩,
  ⟨(4613, 33987, 3), 11, 0x1c300ac262182d⟩,
  ⟨(4613, 33987, 4), 11, 0x29ab22e0b805b0⟩,
  ⟨(4613, 33987, 5), 11, 0x1e066ac86805b0⟩,
  ⟨(4613, 33987, 7), 11, 0x288d22c8b82c2d⟩,
  ⟨(4613, 33987, 8), 11, 0x1c30099a682c2d⟩,
  ⟨(4621, 18615, 2), 11, 0x4150411615848d⟩,
  ⟨(4621, 18615, 4), 11, 0x40ed4b5703048d⟩,
  ⟨(4621, 18615, 5), 11, 0x40ed4b4c15848d⟩,
  ⟨(4621, 18615, 11), 11, 0x40ed404d03048d⟩,
  ⟨(4622, 20121, 5), 11, 0x1c86821ab810e4⟩,
  ⟨(4622, 20121, 8), 11, 0x1c8b225ab810e4⟩,
  ⟨(4622, 20121, 9), 11, 0x1c868248668544⟩,
  ⟨(4622, 20121, 10), 11, 0x1c8b22026810e4⟩,
  ⟨(4622, 20121, 11), 11, 0x282b0a60b68544⟩
]

private theorem aPrefixWords11_11_checked : aPrefixWords11_11.all (CosetSolutionWord.check [] 11) = true := by
  decide +kernel

theorem aPrefixWords11_11_sound (c : Fin 40320) :
    RowSound 11 c (packSavedLanes (CosetSolutionWord.savedLanes aPrefixWords11_11 c)) :=
  CosetSolutionWord.phase_savedLanes_sound aPrefixWords11_11_checked c


end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
