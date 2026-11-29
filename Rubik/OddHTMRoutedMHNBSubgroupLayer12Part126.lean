module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_126 : List RawMixedReplayRow := [
  ⟨⟨7769, 0, []⟩, ⟨7769, #v[0, ((Nat.shiftLeft 1 2836) ||| (Nat.shiftLeft 1 25288)), ((Nat.shiftLeft 1 4961)), 0, ((Nat.shiftLeft 1 24129)), 0, 0, 0, 0, ((Nat.shiftLeft 1 35987)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2567)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25927))], [⟨(some 0), 9774, 14, true, 3404⟩, ⟨(some 2), 7892, 0, false, 7892⟩, ⟨(some 4), 7220, 1, true, 164⟩, ⟨(some 5), 3449, 0, false, 3449⟩, ⟨(some 7), 28648, 7, false, 7107⟩], 0x4000000000004000000000000000000000000040000000000004000008001000⟩, 0⟩,
  ⟨⟨7775, 0, []⟩, ⟨7775, #v[0, 0, ((Nat.shiftLeft 1 12601) ||| (Nat.shiftLeft 1 22571)), 0, 0, 0, ((Nat.shiftLeft 1 22571)), ((Nat.shiftLeft 1 31015)), ((Nat.shiftLeft 1 31015)), 0, 0, 0, ((Nat.shiftLeft 1 19709)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18030)), 0, 0], [⟨(some 0), 9772, 8, false, 2267⟩, ⟨(some 4), 7214, 1, true, 197⟩, ⟨(some 5), 3455, 10, true, 3447⟩], 0x10000000000000000000000020000000000200801000000000008000000⟩, 0⟩,
  ⟨⟨7783, 0, []⟩, ⟨7783, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9800)), 0, ((Nat.shiftLeft 1 3903) ||| (Nat.shiftLeft 1 4743)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9760, 11, true, 7888⟩, ⟨(some 9), 5865, 0, false, 5865⟩], 0x1008000020000000000000000000000⟩, 0⟩,
  ⟨⟨7796, 0, []⟩, ⟨7796, #v[0, 0, 0, ((Nat.shiftLeft 1 22748) ||| (Nat.shiftLeft 1 33194) ||| (Nat.shiftLeft 1 36898)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6115) ||| (Nat.shiftLeft 1 23624) ||| (Nat.shiftLeft 1 36898)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3679) ||| (Nat.shiftLeft 1 39826)), ((Nat.shiftLeft 1 36636))], [⟨(some 0), 9744, 5, false, 3985⟩, ⟨(some 1), 12830, 15, true, 5223⟩, ⟨(some 8), 37952, 7, false, 7669⟩], 0x400010000000000000000000000000000000000002040000000000000c00000000⟩, 0⟩,
  ⟨⟨7850, 0, []⟩, ⟨7850, #v[((Nat.shiftLeft 1 14628)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2535) ||| (Nat.shiftLeft 1 12033)), 0, 0, ((Nat.shiftLeft 1 2535)), 0, 0, ((Nat.shiftLeft 1 2535)), ((Nat.shiftLeft 1 17831) ||| (Nat.shiftLeft 1 28545) ||| (Nat.shiftLeft 1 38639)), 0, ((Nat.shiftLeft 1 12663) ||| (Nat.shiftLeft 1 30191) ||| (Nat.shiftLeft 1 39474)), 0, 0, 0, ((Nat.shiftLeft 1 25656)), 0, ((Nat.shiftLeft 1 15019) ||| (Nat.shiftLeft 1 17292)), 0], [⟨(some 0), 9690, 12, false, 1402⟩, ⟨(some 1), 12897, 0, false, 12897⟩, ⟨(some 2), 7373, 5, true, 7135⟩, ⟨(some 8), 37700, 1, false, 1364⟩, ⟨(some 9), 6425, 0, false, 6425⟩], 0x1010004000000000060000101900000000800000004000000000000000000008⟩, 0⟩,
  ⟨⟨7856, 0, []⟩, ⟨7856, #v[0, 0, ((Nat.shiftLeft 1 16079)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31523)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9193)), 0, 0, ((Nat.shiftLeft 1 16079) ||| (Nat.shiftLeft 1 36830)), 0, 0], [⟨(some 3), 7260, 6, false, 811⟩, ⟨(some 5), 3536, 0, true, 2078⟩, ⟨(some 8), 37689, 1, false, 1367⟩], 0x280000001000000000000000200000000000000000000000000004000000⟩, 0⟩,
  ⟨⟨7859, 0, []⟩, ⟨7859, #v[0, 0, ((Nat.shiftLeft 1 31713)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3410)), 0, 0, ((Nat.shiftLeft 1 3410)), 0, 0], [⟨(some 9), 6414, 5, true, 2347⟩], 0x2000000010000000000000000000000000000000000000000000100000000⟩, 0⟩,
  ⟨⟨7860, 0, []⟩, ⟨7860, #v[0, 0, ((Nat.shiftLeft 1 4025) ||| (Nat.shiftLeft 1 18710) ||| (Nat.shiftLeft 1 30613)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3441)), 0, ((Nat.shiftLeft 1 37321)), ((Nat.shiftLeft 1 3441) ||| (Nat.shiftLeft 1 37321)), 0, 0, ((Nat.shiftLeft 1 22622) ||| (Nat.shiftLeft 1 37321)), 0, ((Nat.shiftLeft 1 37578) ||| (Nat.shiftLeft 1 39442)), 0, 0, 0, (decodePositions 4 0x138ca247242d668585e), 0, ((Nat.shiftLeft 1 3441) ||| (Nat.shiftLeft 1 14481) ||| (Nat.shiftLeft 1 27075))], [⟨(some 0), 9681, 0, false, 9681⟩, ⟨(some 1), 12905, 4, false, 12209⟩, ⟨(some 8), 37693, 1, false, 1366⟩, ⟨(some 9), 6426, 5, false, 1261⟩], 0x4001030000000010100040400000202400000010000000000000000100800000⟩, 0⟩
]

private theorem mhnbReplayRows12_126_checked : mhnbReplayRows12_126.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_126_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_126 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_126_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
