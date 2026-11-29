module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_40 : List RawMixedReplayRow := [
  ⟨⟨1194, 0, []⟩, ⟨1194, #v[((Nat.shiftLeft 1 6261) ||| (Nat.shiftLeft 1 12361)), ((Nat.shiftLeft 1 26698)), ((Nat.shiftLeft 1 23618)), ((Nat.shiftLeft 1 7446)), 0, (decodePositions 4 0xf50019b6c221801f13), ((Nat.shiftLeft 1 12388)), ((Nat.shiftLeft 1 17600) ||| (Nat.shiftLeft 1 19232)), ((Nat.shiftLeft 1 17600) ||| (Nat.shiftLeft 1 31441)), 0, ((Nat.shiftLeft 1 19232) ||| (Nat.shiftLeft 1 31441)), 0, 0, ((Nat.shiftLeft 1 13676) ||| (Nat.shiftLeft 1 17869) ||| (Nat.shiftLeft 1 31441)), ((Nat.shiftLeft 1 9535)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9535)), 0, ((Nat.shiftLeft 1 29940)), ((Nat.shiftLeft 1 26331) ||| (Nat.shiftLeft 1 31360) ||| (Nat.shiftLeft 1 35834)), ((Nat.shiftLeft 1 12388) ||| (Nat.shiftLeft 1 15220))], [⟨(some 0), 1226, 0, false, 1226⟩, ⟨(some 1), 15594, 5, false, 1226⟩, ⟨(some 8), 850, 0, false, 850⟩, ⟨(some 9), 32878, 12, false, 7916⟩], 0xd8090000000400000000000008030000008080000240400b0200000400802006⟩, 0⟩,
  ⟨⟨1195, 0, []⟩, ⟨1195, #v[((Nat.shiftLeft 1 5116)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5116)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5116)), 0, 0, 0], [⟨(some 8), 851, 0, false, 851⟩], 0x2000000000000000000000000000000000004000000000000000000200⟩, 0⟩,
  ⟨⟨1196, 0, []⟩, ⟨1196, #v[0, ((Nat.shiftLeft 1 23515)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6375) ||| (Nat.shiftLeft 1 10487) ||| (Nat.shiftLeft 1 24721)), 0, ((Nat.shiftLeft 1 10487) ||| (Nat.shiftLeft 1 23515)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15596, 11, false, 1244⟩, ⟨(some 8), 849, 0, false, 849⟩], 0x408001020000000000000000000100000⟩, 0⟩,
  ⟨⟨1198, 0, []⟩, ⟨1198, #v[((Nat.shiftLeft 1 1133) ||| (Nat.shiftLeft 1 9050)), ((Nat.shiftLeft 1 15471) ||| (Nat.shiftLeft 1 29162) ||| (Nat.shiftLeft 1 34790)), ((Nat.shiftLeft 1 3167) ||| (Nat.shiftLeft 1 25310)), 0, ((Nat.shiftLeft 1 2416)), 0, 0, 0, ((Nat.shiftLeft 1 1133)), ((Nat.shiftLeft 1 30859)), 0, 0, ((Nat.shiftLeft 1 15471) ||| (Nat.shiftLeft 1 25310)), 0, 0, 0, ((Nat.shiftLeft 1 1133)), ((Nat.shiftLeft 1 9438)), ((Nat.shiftLeft 1 29604)), 0, 0, ((Nat.shiftLeft 1 15471)), 0, 0], [⟨(some 0), 1229, 0, false, 1229⟩, ⟨(some 2), 3967, 10, false, 1194⟩, ⟨(some 3), 4742, 10, false, 1892⟩, ⟨(some 7), 6118, 14, false, 1191⟩], 0x800000004008001000000000008000000040100000000000800042084012⟩, 0⟩,
  ⟨⟨1199, 0, []⟩, ⟨1199, #v[0, 0, ((Nat.shiftLeft 1 3590) ||| (Nat.shiftLeft 1 38345)), ((Nat.shiftLeft 1 15837)), 0, 0, ((Nat.shiftLeft 1 35518)), ((Nat.shiftLeft 1 35826)), ((Nat.shiftLeft 1 15837)), ((Nat.shiftLeft 1 7023)), 0, ((Nat.shiftLeft 1 25888)), ((Nat.shiftLeft 1 31076)), 0, 0, ((Nat.shiftLeft 1 38345)), 0, ((Nat.shiftLeft 1 38345)), 0, 0, ((Nat.shiftLeft 1 15837)), 0, 0, 0], [⟨(some 2), 3966, 6, true, 386⟩, ⟨(some 3), 4743, 10, false, 1847⟩, ⟨(some 4), 1894, 0, false, 1894⟩, ⟨(some 7), 6119, 0, false, 6119⟩, ⟨(some 9), 32875, 6, true, 9043⟩], 0x1000000001000004000000008010000800080200200000001108000000⟩, 0⟩,
  ⟨⟨1209, 0, []⟩, ⟨1209, #v[0, 0, ((Nat.shiftLeft 1 35604)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28408))], [⟨(some 1), 15609, 11, true, 753⟩, ⟨(some 8), 1258, 0, false, 1258⟩], 0x400000000000000000000000000000000000000000000000000000000001000000⟩, 0⟩,
  ⟨⟨1215, 0, []⟩, ⟨1215, #v[((Nat.shiftLeft 1 30835)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20011)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15615, 11, true, 783⟩], 0x8000000000000000000000000000004⟩, 0⟩,
  ⟨⟨1216, 0, []⟩, ⟨1216, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7543)), 0, 0, ((Nat.shiftLeft 1 7543)), 0, 0, 0, 0], [⟨(some 8), 1269, 0, false, 1269⟩], 0x4000000020000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_40_checked : mhnbReplayRows12_40.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_40_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_40 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_40_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
