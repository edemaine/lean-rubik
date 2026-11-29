module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_113 : List RawMixedReplayRow := [
  ⟨⟨6760, 0, []⟩, ⟨6760, #v[0, (decodePositions 4 0xe5021c64c2f5e80fc5), ((Nat.shiftLeft 1 37667)), 0, 0, ((Nat.shiftLeft 1 430)), ((Nat.shiftLeft 1 23583) ||| (Nat.shiftLeft 1 29075)), ((Nat.shiftLeft 1 8935)), ((Nat.shiftLeft 1 8221) ||| (Nat.shiftLeft 1 8935)), 0, 0, ((Nat.shiftLeft 1 4037) ||| (Nat.shiftLeft 1 23583) ||| (Nat.shiftLeft 1 25637)), 0, ((Nat.shiftLeft 1 430)), 0, 0, 0, ((Nat.shiftLeft 1 4037)), ((Nat.shiftLeft 1 4037)), ((Nat.shiftLeft 1 430)), 0, ((Nat.shiftLeft 1 20535)), ((Nat.shiftLeft 1 8221)), 0], [⟨(some 2), 6093, 0, false, 6093⟩, ⟨(some 3), 8998, 15, false, 6884⟩, ⟨(some 4), 9603, 15, true, 1292⟩, ⟨(some 5), 1864, 10, false, 1817⟩, ⟨(some 6), 21737, 1, false, 5877⟩, ⟨(some 7), 27065, 13, true, 6641⟩, ⟨(some 8), 38437, 2, true, 5205⟩], 0x100800000404002000000000010000050000000400404402000000008164000⟩, 0⟩,
  ⟨⟨6761, 0, []⟩, ⟨6761, #v[((Nat.shiftLeft 1 13476)), 0, 0, ((Nat.shiftLeft 1 32334)), 0, 0, 0, ((Nat.shiftLeft 1 7132)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 628) ||| (Nat.shiftLeft 1 7132)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3428) ||| (Nat.shiftLeft 1 17934)), 0, 0, ((Nat.shiftLeft 1 5571)), 0], [⟨(some 1), 11081, 11, false, 6665⟩, ⟨(some 8), 38436, 12, true, 5491⟩, ⟨(some 9), 6509, 13, true, 2002⟩], 0x800000000080000000000000300000000000000004000000000000800000004⟩, 0⟩,
  ⟨⟨6764, 0, []⟩, ⟨6764, #v[0, 0, ((Nat.shiftLeft 1 30778)), 0, 0, 0, ((Nat.shiftLeft 1 30841)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30778)), 0, 0], [⟨(some 8), 38432, 12, true, 7651⟩, ⟨(some 9), 6527, 13, true, 2145⟩], 0x2000000000000000000000000000000000000000008000000000100000000⟩, 0⟩,
  ⟨⟨6783, 0, []⟩, ⟨6783, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6926)), 0, ((Nat.shiftLeft 1 15893)), 0, ((Nat.shiftLeft 1 10002)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 11103, 6, false, 5997⟩, ⟨(some 8), 38414, 15, false, 3766⟩, ⟨(some 9), 6535, 13, true, 1999⟩], 0x1000002000000100000000000000000⟩, 0⟩,
  ⟨⟨6785, 0, []⟩, ⟨6785, #v[0, ((Nat.shiftLeft 1 11324)), 0, 0, 0, ((Nat.shiftLeft 1 20732) ||| (Nat.shiftLeft 1 31579)), 0, 0, ((Nat.shiftLeft 1 15172) ||| (Nat.shiftLeft 1 20732)), 0, 0, 0, ((Nat.shiftLeft 1 3485) ||| (Nat.shiftLeft 1 12901)), 0, 0, ((Nat.shiftLeft 1 11324)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35986)), 0, 0, ((Nat.shiftLeft 1 3485))], [⟨(some 2), 6067, 0, false, 6067⟩, ⟨(some 3), 8934, 6, false, 1124⟩, ⟨(some 6), 21761, 10, false, 6785⟩, ⟨(some 7), 27040, 2, false, 11968⟩, ⟨(some 8), 38413, 15, false, 2301⟩, ⟨(some 9), 6538, 7, true, 185⟩], 0x100000002000000000000002000000018000000002080000028000000000040000⟩, 0⟩,
  ⟨⟨6788, 0, []⟩, ⟨6788, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35421)), 0, ((Nat.shiftLeft 1 30421)), ((Nat.shiftLeft 1 30421)), 0, 0, ((Nat.shiftLeft 1 26583)), 0, ((Nat.shiftLeft 1 30421)), 0, 0, 0, ((Nat.shiftLeft 1 40080)), 0, ((Nat.shiftLeft 1 27923))], [⟨(some 0), 7152, 8, false, 322⟩, ⟨(some 1), 11108, 11, false, 6788⟩, ⟨(some 8), 38409, 15, false, 2349⟩], 0x400001000000000000100000800000002004000010000000000000000000000000⟩, 0⟩,
  ⟨⟨6795, 0, []⟩, ⟨6795, #v[0, ((Nat.shiftLeft 1 28034)), 0, 0, 0, ((Nat.shiftLeft 1 20425)), 0, 0, ((Nat.shiftLeft 1 13821) ||| (Nat.shiftLeft 1 22275)), 0, 0, 0, 0, (decodePositions 5 0x570a0ae060d7c4112a80325), 0, 0, ((Nat.shiftLeft 1 4376) ||| (Nat.shiftLeft 1 22097)), 0, 0, 0, 0, ((Nat.shiftLeft 1 28034)), (decodePositions 4 0x1356613f24198b80320), 0], [⟨(some 0), 7147, 0, false, 7147⟩, ⟨(some 1), 11115, 5, false, 7147⟩, ⟨(some 8), 38477, 2, false, 7916⟩, ⟨(some 9), 6483, 8, false, 850⟩], 0x1818010000000000020000000003000000000000060000010000000000001000⟩, 0⟩,
  ⟨⟨6796, 0, []⟩, ⟨6796, #v[0, 0, ((Nat.shiftLeft 1 38800)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1680) ||| (Nat.shiftLeft 1 35490)), 0, (decodePositions 4 0xf32c16da8246400690), 0, 0, 0, ((Nat.shiftLeft 1 21476)), 0, ((Nat.shiftLeft 1 29149)), ((Nat.shiftLeft 1 35490)), 0, 0, 0, 0, (decodePositions 5 0x78dc0f0c21c7742b5281e67)], [⟨(some 0), 7151, 0, false, 7151⟩, ⟨(some 1), 11116, 11, false, 7140⟩, ⟨(some 8), 38473, 2, true, 5204⟩, ⟨(some 9), 6484, 14, true, 64⟩], 0xc00000000000000110000040000000000404000030000000000000000080000000⟩, 0⟩
]

private theorem mhnbReplayRows12_113_checked : mhnbReplayRows12_113.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_113_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_113 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_113_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
