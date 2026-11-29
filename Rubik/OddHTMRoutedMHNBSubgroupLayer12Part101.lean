module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_101 : List RawMixedReplayRow := [
  ⟨⟨6157, 0, []⟩, ⟨6157, #v[((Nat.shiftLeft 1 10865) ||| (Nat.shiftLeft 1 22611)), ((Nat.shiftLeft 1 753) ||| (Nat.shiftLeft 1 2238)), 0, 0, ((Nat.shiftLeft 1 26559)), ((Nat.shiftLeft 1 5826)), 0, ((Nat.shiftLeft 1 27304)), 0, ((Nat.shiftLeft 1 753) ||| (Nat.shiftLeft 1 2238)), 0, 0, ((Nat.shiftLeft 1 15589)), ((Nat.shiftLeft 1 22611)), 0, 0, ((Nat.shiftLeft 1 27304)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15589)), 0, ((Nat.shiftLeft 1 2238) ||| (Nat.shiftLeft 1 15589) ||| (Nat.shiftLeft 1 20543))], [⟨(some 3), 9749, 11, true, 7675⟩, ⟨(some 4), 6870, 5, false, 327⟩, ⟨(some 5), 783, 0, false, 783⟩, ⟨(some 8), 36160, 1, true, 6208⟩, ⟨(some 9), 7611, 9, true, 6199⟩], 0x4c0002000000000000002000000010040000000100000800000802000000030420⟩, 0⟩,
  ⟨⟨6159, 0, []⟩, ⟨6159, #v[((Nat.shiftLeft 1 30528)), 0, 0, ((Nat.shiftLeft 1 17514)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18130)), 0, 0, 0, ((Nat.shiftLeft 1 38106)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5691)), 0, 0, 0], [⟨(some 0), 6347, 0, false, 6347⟩, ⟨(some 1), 10477, 11, false, 1829⟩, ⟨(some 8), 36156, 3, false, 1843⟩], 0x40000000000000080000000000008000000000000000040000000002⟩, 0⟩,
  ⟨⟨6160, 0, []⟩, ⟨6160, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1493)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6002) ||| (Nat.shiftLeft 1 27332)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6343, 3, false, 5495⟩, ⟨(some 8), 36158, 1, true, 6269⟩, ⟨(some 9), 7613, 5, true, 7111⟩], 0x60000000000000000000000000040000000000000000000⟩, 0⟩,
  ⟨⟨6165, 0, []⟩, ⟨6165, #v[0, 0, ((Nat.shiftLeft 1 28090)), 0, ((Nat.shiftLeft 1 11577)), 0, ((Nat.shiftLeft 1 12686)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2169)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7281)), 0, 0, 0, 0, 0, 0], [⟨(some 3), 9750, 14, true, 1124⟩, ⟨(some 6), 21165, 4, true, 6785⟩, ⟨(some 8), 36146, 1, true, 6386⟩], 0x10000000000000010000000000000000400001000020000000⟩, 0⟩,
  ⟨⟨6167, 0, []⟩, ⟨6167, #v[((Nat.shiftLeft 1 28888)), ((Nat.shiftLeft 1 12535) ||| (Nat.shiftLeft 1 19581) ||| (Nat.shiftLeft 1 36427)), 0, 0, 0, ((Nat.shiftLeft 1 5848)), ((Nat.shiftLeft 1 11758)), ((Nat.shiftLeft 1 5848) ||| (Nat.shiftLeft 1 8495)), ((Nat.shiftLeft 1 5848) ||| (Nat.shiftLeft 1 20979)), 0, ((Nat.shiftLeft 1 4672) ||| (Nat.shiftLeft 1 22447)), ((Nat.shiftLeft 1 11119)), ((Nat.shiftLeft 1 36427)), ((Nat.shiftLeft 1 20979)), (decodePositions 4 0xb76815ebc28f9816d8), ((Nat.shiftLeft 1 3515)), ((Nat.shiftLeft 1 5848) ||| (Nat.shiftLeft 1 20979) ||| (Nat.shiftLeft 1 22447)), 0, 0, ((Nat.shiftLeft 1 5848)), 0, ((Nat.shiftLeft 1 19581)), (decodePositions 4 0xb76815ebc28f9816d8), 0], [⟨(some 0), 6340, 4, true, 901⟩, ⟨(some 2), 9024, 9, true, 3985⟩, ⟨(some 4), 6880, 0, false, 6880⟩, ⟨(some 5), 787, 0, true, 781⟩, ⟨(some 6), 21167, 9, false, 6041⟩, ⟨(some 7), 26227, 5, true, 6092⟩], 0x48080000010000000480040a080008010500000082800200400000000004080⟩, 0⟩,
  ⟨⟨6184, 0, []⟩, ⟨6184, #v[((Nat.shiftLeft 1 25004)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25004)), 0, ((Nat.shiftLeft 1 25004)), ((Nat.shiftLeft 1 25004)), 0, ((Nat.shiftLeft 1 21669)), 0, 0, ((Nat.shiftLeft 1 21669) ||| (Nat.shiftLeft 1 25004)), ((Nat.shiftLeft 1 25004)), 0, ((Nat.shiftLeft 1 25004)), 0, 0, ((Nat.shiftLeft 1 25004)), 0, 0, ((Nat.shiftLeft 1 39319)), 0], [⟨(some 0), 6319, 8, false, 5265⟩, ⟨(some 3), 9835, 11, true, 6149⟩, ⟨(some 6), 21184, 6, false, 5819⟩], 0x200000000040000001000020008000000200000020200000800000000000010⟩, 0⟩,
  ⟨⟨6185, 0, []⟩, ⟨6185, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9246)), 0, 0, ((Nat.shiftLeft 1 35166)), 0, 0, ((Nat.shiftLeft 1 35166)), 0, 0], [⟨(some 0), 6318, 9, false, 2303⟩, ⟨(some 1), 10457, 11, false, 1481⟩], 0x10000000080000000800000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6188, 0, []⟩, ⟨6188, #v[0, ((Nat.shiftLeft 1 1723) ||| (Nat.shiftLeft 1 3421)), ((Nat.shiftLeft 1 36323)), 0, ((Nat.shiftLeft 1 16289)), 0, ((Nat.shiftLeft 1 2893) ||| (Nat.shiftLeft 1 32742)), 0, ((Nat.shiftLeft 1 10560)), 0, ((Nat.shiftLeft 1 10273)), 0, ((Nat.shiftLeft 1 10240)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21561)), 0, ((Nat.shiftLeft 1 18491) ||| (Nat.shiftLeft 1 29861)), ((Nat.shiftLeft 1 16289)), 0, ((Nat.shiftLeft 1 46) ||| (Nat.shiftLeft 1 26094) ||| (Nat.shiftLeft 1 36323))], [⟨(some 1), 10460, 11, false, 1484⟩, ⟨(some 2), 9089, 11, true, 6237⟩, ⟨(some 4), 6853, 5, false, 5787⟩, ⟨(some 5), 765, 0, false, 765⟩, ⟨(some 7), 26205, 2, true, 12897⟩, ⟨(some 8), 36236, 13, false, 6188⟩, ⟨(some 9), 7654, 0, false, 7654⟩], 0xe00002000080001000000000000000020000020000080001800040000008012000⟩, 0⟩
]

private theorem mhnbReplayRows12_101_checked : mhnbReplayRows12_101.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_101_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_101 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_101_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
