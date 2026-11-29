module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_89 : List RawMixedReplayRow := [
  ⟨⟨5397, 0, []⟩, ⟨5397, #v[0, ((Nat.shiftLeft 1 27222)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12249)), 0, 0, ((Nat.shiftLeft 1 27222)), 0, 0, 0, 0, ((Nat.shiftLeft 1 37437)), 0, 0, 0, 0, 0, 0], [⟨(some 0), 5665, 12, false, 3385⟩, ⟨(some 9), 8757, 7, false, 1955⟩], 0x100000000000400000000010000000000000000000200000⟩, 0⟩,
  ⟨⟨5399, 0, []⟩, ⟨5399, #v[((Nat.shiftLeft 1 23704) ||| (Nat.shiftLeft 1 35682)), 0, 0, ((Nat.shiftLeft 1 11421) ||| (Nat.shiftLeft 1 23704)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17251) ||| (Nat.shiftLeft 1 23704) ||| (Nat.shiftLeft 1 39544)), 0, 0, 0, ((Nat.shiftLeft 1 2608)), ((Nat.shiftLeft 1 2648) ||| (Nat.shiftLeft 1 3769)), 0, 0, 0, ((Nat.shiftLeft 1 20644)), 0, 0, ((Nat.shiftLeft 1 37190)), 0, 0, 0], [⟨(some 0), 5668, 5, false, 1825⟩, ⟨(some 4), 5372, 0, false, 5372⟩, ⟨(some 5), 2635, 0, false, 2635⟩, ⟨(some 7), 25675, 11, true, 1829⟩], 0x200000008000000000011040000000000400000000000004000000040⟩, 0⟩,
  ⟨⟨5425, 0, []⟩, ⟨5425, #v[0, ((Nat.shiftLeft 1 7952) ||| (Nat.shiftLeft 1 32367)), 0, ((Nat.shiftLeft 1 6575)), 0, ((Nat.shiftLeft 1 6575)), ((Nat.shiftLeft 1 7952)), 0, ((Nat.shiftLeft 1 20184) ||| (Nat.shiftLeft 1 36825)), 0, ((Nat.shiftLeft 1 6575)), 0, 0, ((Nat.shiftLeft 1 36825)), ((Nat.shiftLeft 1 20184) ||| (Nat.shiftLeft 1 36825)), 0, 0, ((Nat.shiftLeft 1 7952) ||| (Nat.shiftLeft 1 32367)), 0, ((Nat.shiftLeft 1 36825)), 0, ((Nat.shiftLeft 1 7952)), ((Nat.shiftLeft 1 6575)), 0], [⟨(some 0), 5637, 0, true, 5441⟩, ⟨(some 2), 5432, 9, true, 1111⟩, ⟨(some 4), 5446, 5, true, 1111⟩, ⟨(some 5), 2455, 0, true, 1111⟩, ⟨(some 7), 25495, 11, true, 1111⟩, ⟨(some 8), 39751, 8, false, 9055⟩], 0x101000002000010000000040004000000008001000008001000000400100000⟩, 0⟩,
  ⟨⟨5427, 0, []⟩, ⟨5427, #v[((Nat.shiftLeft 1 19644)), 0, 0, ((Nat.shiftLeft 1 3315)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 750) ||| (Nat.shiftLeft 1 3315)), 0, 0, 0, ((Nat.shiftLeft 1 21879) ||| (Nat.shiftLeft 1 36179)), 0, ((Nat.shiftLeft 1 36179)), 0, 0, ((Nat.shiftLeft 1 21879)), 0, 0, 0, 0], [⟨(some 2), 5435, 0, true, 5367⟩, ⟨(some 4), 5442, 5, true, 1105⟩, ⟨(some 8), 39753, 8, false, 6207⟩, ⟨(some 9), 9057, 5, false, 6207⟩], 0x100000040000102000000000080000000000000000004000000200⟩, 0⟩,
  ⟨⟨5429, 0, []⟩, ⟨5429, #v[0, (decodePositions 5 0x71ec0858a108340d730108c), ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 14374)), 0, ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 30594)), 0, ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 35779)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 22846)), 0, 0, 0, (decodePositions 5 0x9226117861de08263381ae6), 0, ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 17093) ||| (Nat.shiftLeft 1 27743)), ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 37414)), 0, 0, ((Nat.shiftLeft 1 2533) ||| (Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 35779)), 0, ((Nat.shiftLeft 1 6886) ||| (Nat.shiftLeft 1 27032))], [⟨(some 2), 5430, 5, false, 295⟩, ⟨(some 4), 5445, 0, false, 5445⟩, ⟨(some 5), 2459, 0, true, 1239⟩, ⟨(some 7), 25499, 11, true, 1187⟩], 0x90000140000004203400029000000000240000000000000a000048000180a4000⟩, 0⟩,
  ⟨⟨5440, 0, []⟩, ⟨5440, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 11941) ||| (Nat.shiftLeft 1 34091)), 0, 0, 0, 0, ((Nat.shiftLeft 1 13988)), 0, 0, ((Nat.shiftLeft 1 12200)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33009)), ((Nat.shiftLeft 1 11941)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11941))], [⟨(some 2), 5447, 11, true, 5399⟩, ⟨(some 4), 5433, 0, true, 5399⟩, ⟨(some 5), 2465, 0, true, 1413⟩, ⟨(some 7), 25505, 11, true, 1413⟩], 0x200000000000004008000000000000020000000200000000000000800000000000⟩, 0⟩,
  ⟨⟨5441, 0, []⟩, ⟨5441, #v[((Nat.shiftLeft 1 20308)), 0, ((Nat.shiftLeft 1 31398)), ((Nat.shiftLeft 1 20308)), ((Nat.shiftLeft 1 31398)), ((Nat.shiftLeft 1 20308)), ((Nat.shiftLeft 1 31398)), ((Nat.shiftLeft 1 20308)), 0, 0, 0, ((Nat.shiftLeft 1 31398)), 0, ((Nat.shiftLeft 1 11357) ||| (Nat.shiftLeft 1 20308)), 0, 0, ((Nat.shiftLeft 1 11357)), 0, 0, ((Nat.shiftLeft 1 20308)), ((Nat.shiftLeft 1 11357)), ((Nat.shiftLeft 1 31398)), 0, ((Nat.shiftLeft 1 31398))], [⟨(some 4), 5432, 9, true, 1111⟩, ⟨(some 5), 2464, 0, true, 1312⟩, ⟨(some 9), 9064, 10, true, 6987⟩], 0x80000104000400000040000000210000040000000008000820002008010000400⟩, 0⟩,
  ⟨⟨5444, 0, []⟩, ⟨5444, #v[0, 0, ((Nat.shiftLeft 1 38389)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38389)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24692)), 0, 0], [⟨(some 2), 5428, 5, true, 1825⟩, ⟨(some 4), 5436, 9, true, 1825⟩], 0x40000000000000000000000000040000000000000000000000008000000⟩, 0⟩
]

private theorem mhnbReplayRows12_89_checked : mhnbReplayRows12_89.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_89_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_89 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_89_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
