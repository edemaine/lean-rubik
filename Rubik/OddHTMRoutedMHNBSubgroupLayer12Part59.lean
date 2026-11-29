module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_59 : List RawMixedReplayRow := [
  ⟨⟨1885, 0, []⟩, ⟨1885, #v[0, 0, ((Nat.shiftLeft 1 6864)), ((Nat.shiftLeft 1 25178)), 0, 0, 0, ((Nat.shiftLeft 1 19434) ||| (Nat.shiftLeft 1 34598)), ((Nat.shiftLeft 1 7328)), 0, 0, 0, ((Nat.shiftLeft 1 17766)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26112)), 0, ((Nat.shiftLeft 1 26112) ||| (Nat.shiftLeft 1 36803))], [⟨(some 0), 1976, 6, false, 1142⟩, ⟨(some 3), 3977, 15, true, 2074⟩, ⟨(some 8), 3092, 0, false, 3092⟩], 0x400001000000000000000000000000010000000000024040000000040080000000⟩, 0⟩,
  ⟨⟨1887, 0, []⟩, ⟨1887, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 568)), 0, ((Nat.shiftLeft 1 21844)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15256)), 0, 0, 0], [⟨(some 2), 1183, 0, false, 1183⟩, ⟨(some 7), 6801, 0, false, 6801⟩], 0x80000000000000000000000000000000000100008000000000000000⟩, 0⟩,
  ⟨⟨1888, 0, []⟩, ⟨1888, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3033) ||| (Nat.shiftLeft 1 5603)), 0, 0, ((Nat.shiftLeft 1 30790)), ((Nat.shiftLeft 1 9519)), 0, 0, ((Nat.shiftLeft 1 12976)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9519)), 0, ((Nat.shiftLeft 1 19190)), 0, ((Nat.shiftLeft 1 30790)), ((Nat.shiftLeft 1 744) ||| (Nat.shiftLeft 1 5603) ||| (Nat.shiftLeft 1 29761)), 0, 0], [⟨(some 2), 1187, 0, false, 1187⟩, ⟨(some 7), 6802, 0, false, 6802⟩, ⟨(some 8), 3091, 10, true, 2119⟩], 0x842000004000000800000000000010000001004000000010800000000000⟩, 0⟩,
  ⟨⟨1889, 0, []⟩, ⟨1889, #v[0, 0, 0, ((Nat.shiftLeft 1 19101)), 0, 0, 0, ((Nat.shiftLeft 1 11909) ||| (Nat.shiftLeft 1 19101)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15299) ||| (Nat.shiftLeft 1 19101)), 0, 0, ((Nat.shiftLeft 1 15299)), ((Nat.shiftLeft 1 11909)), 0, 0, 0], [⟨(some 4), 4748, 0, true, 2372⟩, ⟨(some 5), 21796, 4, false, 5224⟩, ⟨(some 9), 32128, 2, false, 11854⟩], 0x400400000042000000000000000000000008400000000080000000000⟩, 0⟩,
  ⟨⟨1890, 0, []⟩, ⟨1890, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33760)), 0, 0, 0, 0], [⟨(some 2), 1196, 0, false, 1196⟩], 0x100000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1892, 0, []⟩, ⟨1892, #v[0, ((Nat.shiftLeft 1 986) ||| (Nat.shiftLeft 1 37630)), ((Nat.shiftLeft 1 7347) ||| (Nat.shiftLeft 1 7541)), 0, ((Nat.shiftLeft 1 39605)), 0, ((Nat.shiftLeft 1 986)), 0, 0, ((Nat.shiftLeft 1 24295)), 0, ((Nat.shiftLeft 1 986) ||| (Nat.shiftLeft 1 39197)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11335)), ((Nat.shiftLeft 1 986) ||| (Nat.shiftLeft 1 10078)), 0, 0, ((Nat.shiftLeft 1 7541)), 0, 0], [⟨(some 2), 1194, 0, false, 1194⟩, ⟨(some 7), 6811, 3, false, 1191⟩, ⟨(some 9), 32133, 12, false, 7149⟩], 0x40000014000400000000000000a00000800000010000000800040204000⟩, 0⟩,
  ⟨⟨1893, 0, []⟩, ⟨1893, #v[((Nat.shiftLeft 1 30053)), 0, 0, ((Nat.shiftLeft 1 28202)), 0, ((Nat.shiftLeft 1 12824)), 0, ((Nat.shiftLeft 1 12824) ||| (Nat.shiftLeft 1 28202)), ((Nat.shiftLeft 1 12824)), 0, ((Nat.shiftLeft 1 12824) ||| (Nat.shiftLeft 1 28202)), 0, 0, ((Nat.shiftLeft 1 28202)), ((Nat.shiftLeft 1 12824) ||| (Nat.shiftLeft 1 16457)), 0, ((Nat.shiftLeft 1 12824)), 0, 0, 0, ((Nat.shiftLeft 1 12824)), 0, 0, 0], [⟨(some 8), 3083, 10, true, 2127⟩, ⟨(some 9), 32132, 7, true, 6061⟩], 0x2000000000020000180100000000800002004000010000040000000200⟩, 0⟩,
  ⟨⟨1894, 0, []⟩, ⟨1894, #v[((Nat.shiftLeft 1 239) ||| (Nat.shiftLeft 1 10329) ||| (Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 21077) ||| (Nat.shiftLeft 1 36857) ||| (Nat.shiftLeft 1 38560)), ((Nat.shiftLeft 1 1787)), ((Nat.shiftLeft 1 20965)), 0, ((Nat.shiftLeft 1 4750) ||| (Nat.shiftLeft 1 20965) ||| (Nat.shiftLeft 1 24755)), ((Nat.shiftLeft 1 16042)), ((Nat.shiftLeft 1 20965)), (decodePositions 4 0xf82414794210302859), 0, ((Nat.shiftLeft 1 20965) ||| (Nat.shiftLeft 1 39052)), ((Nat.shiftLeft 1 6416)), ((Nat.shiftLeft 1 6416) ||| (Nat.shiftLeft 1 20953)), ((Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 20953)), ((Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 6416) ||| (Nat.shiftLeft 1 9178) ||| (Nat.shiftLeft 1 20953)), ((Nat.shiftLeft 1 16042)), ((Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 6094) ||| (Nat.shiftLeft 1 20953) ||| (Nat.shiftLeft 1 38492)), ((Nat.shiftLeft 1 16071) ||| (Nat.shiftLeft 1 20965)), ((Nat.shiftLeft 1 6416) ||| (Nat.shiftLeft 1 20953) ||| (Nat.shiftLeft 1 38560))], [⟨(some 0), 1973, 10, false, 161⟩, ⟨(some 1), 17015, 3, false, 6105⟩, ⟨(some 3), 3966, 6, true, 386⟩, ⟨(some 4), 4743, 10, false, 1847⟩, ⟨(some 5), 21811, 3, false, 1385⟩, ⟨(some 6), 27093, 12, false, 7173⟩, ⟨(some 8), 3079, 10, false, 2743⟩, ⟨(some 9), 32130, 2, false, 13986⟩], 0x104180430040401006102010008002012004010002060081012100004000818604⟩, 0⟩
]

private theorem mhnbReplayRows12_59_checked : mhnbReplayRows12_59.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_59_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_59 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_59_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
