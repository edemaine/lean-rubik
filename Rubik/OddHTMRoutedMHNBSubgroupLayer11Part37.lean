module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_37 : List RawMixedReplayRow := [
  ⟨⟨2732, 0, []⟩, ⟨2732, #v[0, 0, 0, ((Nat.shiftLeft 1 5492)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2177, 13, true, 65⟩], 0x4000000000⟩, 0⟩,
  ⟨⟨2743, 0, []⟩, ⟨2743, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 35956)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 40266)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18423)), 0, 0, 0], [⟨(some 0), 4720, 10, false, 1894⟩, ⟨(some 4), 2239, 0, false, 2239⟩, ⟨(some 8), 2669, 0, true, 2067⟩], 0x20000000000000000000000000800000000000000002000000000000⟩, 0⟩,
  ⟨⟨2810, 0, []⟩, ⟨2810, #v[((Nat.shiftLeft 1 8822)), ((Nat.shiftLeft 1 3344)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3344)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3344)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 4650, 12, false, 1410⟩, ⟨(some 4), 2691, 10, false, 2381⟩, ⟨(some 5), 23690, 4, true, 5362⟩], 0x2000000000000020000000000000000000000000000010002⟩, 0⟩,
  ⟨⟨2840, 0, []⟩, ⟨2840, #v[0, 0, ((Nat.shiftLeft 1 26808)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17961, 8, false, 7751⟩], 0x1000000⟩, 0⟩,
  ⟨⟨2996, 0, []⟩, ⟨2996, #v[((Nat.shiftLeft 1 18097)), (decodePositions 11 0x20ca8409487e0f0ed2419120251883822039c805c200b1e80b72), ((Nat.shiftLeft 1 2199) ||| (Nat.shiftLeft 1 8807)), ((Nat.shiftLeft 1 8200) ||| (Nat.shiftLeft 1 12463)), ((Nat.shiftLeft 1 2930) ||| (Nat.shiftLeft 1 4711) ||| (Nat.shiftLeft 1 13900)), 0, ((Nat.shiftLeft 1 6501) ||| (Nat.shiftLeft 1 25672) ||| (Nat.shiftLeft 1 30503)), ((Nat.shiftLeft 1 8432) ||| (Nat.shiftLeft 1 18941) ||| (Nat.shiftLeft 1 19635)), ((Nat.shiftLeft 1 26656)), (decodePositions 4 0x1099e1a68823fe841d1), ((Nat.shiftLeft 1 29811)), ((Nat.shiftLeft 1 6595) ||| (Nat.shiftLeft 1 26973)), ((Nat.shiftLeft 1 8807) ||| (Nat.shiftLeft 1 13250)), ((Nat.shiftLeft 1 7) ||| (Nat.shiftLeft 1 4537) ||| (Nat.shiftLeft 1 36216)), 0, ((Nat.shiftLeft 1 25672) ||| (Nat.shiftLeft 1 33999)), ((Nat.shiftLeft 1 15890)), 0, ((Nat.shiftLeft 1 28226)), ((Nat.shiftLeft 1 18448)), ((Nat.shiftLeft 1 4537)), (decodePositions 5 0x7f0b0ee4e128c40d378163d), ((Nat.shiftLeft 1 9104)), ((Nat.shiftLeft 1 32523) ||| (Nat.shiftLeft 1 33065))], [⟨(some 0), 3624, 0, false, 3624⟩, ⟨(some 1), 18476, 2, false, 9535⟩, ⟨(some 4), 3092, 0, false, 3092⟩, ⟨(some 8), 1449, 0, false, 1449⟩, ⟨(some 9), 33476, 2, false, 7412⟩], 0x405003010200080080000480800011006005002030200498000020640500b03200⟩, 0⟩,
  ⟨⟨3020, 0, []⟩, ⟨3020, #v[((Nat.shiftLeft 1 26027)), 0, 0, 0, ((Nat.shiftLeft 1 38751)), 0, 0, ((Nat.shiftLeft 1 26027)), ((Nat.shiftLeft 1 26027)), 0, ((Nat.shiftLeft 1 26027) ||| (Nat.shiftLeft 1 40136)), 0, ((Nat.shiftLeft 1 22210)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14925)), 0, 0, 0, ((Nat.shiftLeft 1 29653)), ((Nat.shiftLeft 1 26027)), 0], [⟨(some 0), 3720, 3, false, 25⟩, ⟨(some 8), 1857, 0, false, 1857⟩, ⟨(some 9), 33284, 2, false, 7652⟩], 0x802000000000000100000000000400000800002004000000000200000000200⟩, 0⟩,
  ⟨⟨3023, 0, []⟩, ⟨3023, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29119)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 3724, 4, false, 468⟩], 0x400000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3043, 0, []⟩, ⟨3043, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23669)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 20351, 2, true, 1263⟩], 0x200000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_37_checked : mhnbReplayRows11_37.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_37_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_37 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_37_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
