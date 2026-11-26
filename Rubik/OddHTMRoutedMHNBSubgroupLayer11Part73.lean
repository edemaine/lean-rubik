module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_73 : List RawMixedReplayRow := [
  ⟨⟨17882, 0, []⟩, ⟨17882, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28560)), 0, 0, 0, 0, 0], [⟨(some 1), 2780, 10, false, 1386⟩], 0x100000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨17930, 0, []⟩, ⟨17930, #v[0, 0, 0, ((Nat.shiftLeft 1 19865) ||| (Nat.shiftLeft 1 36086)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19865) ||| (Nat.shiftLeft 1 36086)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 37971, 6, false, 6214⟩, ⟨(some 7), 17192, 8, false, 6214⟩], 0x48000000000000000000000000000024000000000⟩, 0⟩,
  ⟨⟨17972, 0, []⟩, ⟨17972, #v[0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0xf1aa1dce4111200e2d), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30521) ||| (Nat.shiftLeft 1 30933)), 0, 0, ((Nat.shiftLeft 1 30521)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 19728, 14, false, 788⟩, ⟨(some 4), 38009, 1, false, 8565⟩, ⟨(some 5), 18695, 2, false, 8565⟩], 0x4000000010000000000000000440000000000000000000⟩, 0⟩,
  ⟨⟨18983, 0, []⟩, ⟨18983, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38454)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 29102, 9, false, 2613⟩], 0x200000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨19098, 0, []⟩, ⟨19098, #v[0, ((Nat.shiftLeft 1 8460)), 0, 0, ((Nat.shiftLeft 1 18004)), 0, ((Nat.shiftLeft 1 18004)), 0, 0, 0, 0, ((Nat.shiftLeft 1 18004)), 0, 0, 0, ((Nat.shiftLeft 1 18004)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8460) ||| (Nat.shiftLeft 1 18004)), 0, 0], [⟨(some 2), 14817, 10, false, 14087⟩, ⟨(some 4), 36473, 4, false, 14087⟩, ⟨(some 5), 19245, 6, false, 14087⟩, ⟨(some 7), 19055, 15, false, 14087⟩], 0x900000000000000004000000000080000000000000800002000000004000⟩, 0⟩,
  ⟨⟨19244, 0, []⟩, ⟨19244, #v[0, 0, ((Nat.shiftLeft 1 19036)), ((Nat.shiftLeft 1 6106) ||| (Nat.shiftLeft 1 10721)), 0, 0, 0, 0, (decodePositions 4 0x109ba1a72014f0817da), 0, ((Nat.shiftLeft 1 6106) ||| (Nat.shiftLeft 1 10721)), 0, 0, ((Nat.shiftLeft 1 6106) ||| (Nat.shiftLeft 1 10721)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19036)), 0, 0, 0, 0, 0], [⟨(some 0), 18456, 5, true, 2996⟩, ⟨(some 1), 3644, 0, true, 2996⟩], 0x100000000000003000000018000060000000000000c01000000⟩, 0⟩,
  ⟨⟨28048, 0, []⟩, ⟨28048, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27168)), 0], [⟨(some 9), 26575, 5, true, 7412⟩], 0x1000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨29424, 0, []⟩, ⟨29424, #v[((Nat.shiftLeft 1 16844)), 0, 0, ((Nat.shiftLeft 1 6612) ||| (Nat.shiftLeft 1 16844) ||| (Nat.shiftLeft 1 38371)), ((Nat.shiftLeft 1 26450)), (decodePositions 4 0x118e22083420e601384), ((Nat.shiftLeft 1 26450)), (decodePositions 5 0x6f5c083980eac0136800664), ((Nat.shiftLeft 1 1636) ||| (Nat.shiftLeft 1 16844)), (decodePositions 4 0x12cb41d5683aa5071e8), (decodePositions 7 0x25b14458d041700537004e1008a0005e8), ((Nat.shiftLeft 1 30026) ||| (Nat.shiftLeft 1 30042) ||| (Nat.shiftLeft 1 38490)), 0, (decodePositions 5 0x96c512c60105c0195001140), ((Nat.shiftLeft 1 6612) ||| (Nat.shiftLeft 1 16844) ||| (Nat.shiftLeft 1 38371)), ((Nat.shiftLeft 1 30042)), (decodePositions 4 0xdeb819168262e041cc), ((Nat.shiftLeft 1 10840) ||| (Nat.shiftLeft 1 30026) ||| (Nat.shiftLeft 1 30042)), ((Nat.shiftLeft 1 30042)), (decodePositions 7 0x25b144b18041700654006a20097381140), (decodePositions 5 0x6de9098b81073012be00664), ((Nat.shiftLeft 1 30026) ||| (Nat.shiftLeft 1 30042)), (decodePositions 9 0x96c5116342083420b802ac3053700826c08a0005e8), ((Nat.shiftLeft 1 30026) ||| (Nat.shiftLeft 1 30042))], [⟨(some 0), 33476, 2, false, 7412⟩, ⟨(some 1), 29431, 4, false, 7412⟩, ⟨(some 2), 29665, 9, false, 9294⟩, ⟨(some 3), 26676, 6, true, 2076⟩, ⟨(some 4), 26442, 6, false, 9294⟩, ⟨(some 5), 9294, 0, false, 9294⟩, ⟨(some 6), 4284, 0, true, 2076⟩, ⟨(some 7), 24386, 10, false, 9294⟩], 0x2000b80406808c0202404801058003000040148981103400809400424000000040⟩, 0⟩
]

private theorem mhnbReplayRows11_73_checked : mhnbReplayRows11_73.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_73_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_73 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_73_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
