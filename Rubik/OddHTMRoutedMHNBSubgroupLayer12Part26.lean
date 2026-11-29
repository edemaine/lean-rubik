module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_26 : List RawMixedReplayRow := [
  ⟨⟨925, 0, []⟩, ⟨925, #v[0, ((Nat.shiftLeft 1 1199)), 0, ((Nat.shiftLeft 1 201)), 0, 0, 0, ((Nat.shiftLeft 1 22514)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21859)), ((Nat.shiftLeft 1 39320)), 0, 0], [⟨(some 0), 896, 0, false, 896⟩, ⟨(some 1), 15325, 12, false, 333⟩, ⟨(some 8), 1172, 0, false, 1172⟩, ⟨(some 9), 32593, 3, true, 2331⟩], 0x12000000000000000000000000000000000004000000000000800200000⟩, 0⟩,
  ⟨⟨926, 0, []⟩, ⟨926, #v[0, 0, ((Nat.shiftLeft 1 36904)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36904)), ((Nat.shiftLeft 1 20025)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1174, 0, false, 1174⟩], 0x801000000000000000000080000000⟩, 0⟩,
  ⟨⟨928, 0, []⟩, ⟨928, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3974) ||| (Nat.shiftLeft 1 20134)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4302)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 895, 0, false, 895⟩, ⟨(some 1), 15328, 11, false, 1432⟩, ⟨(some 9), 32596, 13, false, 6076⟩], 0x10000000000040400000000000⟩, 0⟩,
  ⟨⟨929, 0, []⟩, ⟨929, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1574)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34756)), ((Nat.shiftLeft 1 14847)), 0, ((Nat.shiftLeft 1 1574)), ((Nat.shiftLeft 1 6050)), ((Nat.shiftLeft 1 1574) ||| (Nat.shiftLeft 1 34867)), ((Nat.shiftLeft 1 19050))], [⟨(some 2), 3713, 10, false, 2217⟩, ⟨(some 4), 2156, 0, false, 2156⟩, ⟨(some 5), 21076, 10, true, 5368⟩, ⟨(some 6), 26117, 4, true, 1389⟩], 0x40100400200000200400000000000000000000000000000001000000000000000⟩, 0⟩,
  ⟨⟨931, 0, []⟩, ⟨931, #v[0, ((Nat.shiftLeft 1 7030)), ((Nat.shiftLeft 1 25076)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1850)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25076))], [⟨(some 0), 891, 4, true, 309⟩, ⟨(some 1), 15331, 2, true, 305⟩, ⟨(some 8), 1160, 0, false, 1160⟩], 0x4000000000000000000000000000000000001000000000000000000000802000⟩, 0⟩,
  ⟨⟨934, 0, []⟩, ⟨934, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16490)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 1159, 0, false, 1159⟩], 0x20000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨935, 0, []⟩, ⟨935, #v[((Nat.shiftLeft 1 4927)), 0, ((Nat.shiftLeft 1 28118)), ((Nat.shiftLeft 1 5469)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11737)), ((Nat.shiftLeft 1 21542)), 0, ((Nat.shiftLeft 1 1126)), 0, 0, ((Nat.shiftLeft 1 1126)), 0, ((Nat.shiftLeft 1 2081) ||| (Nat.shiftLeft 1 6143)), ((Nat.shiftLeft 1 28118)), ((Nat.shiftLeft 1 2796) ||| (Nat.shiftLeft 1 10205) ||| (Nat.shiftLeft 1 23786)), 0], [⟨(some 0), 892, 4, true, 69⟩, ⟨(some 8), 1158, 0, false, 1158⟩, ⟨(some 9), 32612, 13, false, 6092⟩], 0x809004020010000000080000200400000000000000000000000040080000400⟩, 0⟩,
  ⟨⟨944, 0, []⟩, ⟨944, #v[0, ((Nat.shiftLeft 1 9249)), ((Nat.shiftLeft 1 32851)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1929) ||| (Nat.shiftLeft 1 3221)), 0, 0, ((Nat.shiftLeft 1 3233) ||| (Nat.shiftLeft 1 6724)), ((Nat.shiftLeft 1 21157)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32851)), 0, 0], [⟨(some 8), 1136, 0, false, 1136⟩, ⟨(some 9), 32625, 15, false, 6455⟩], 0x2000000000000000000000000400c00000002000000000000000100200000⟩, 0⟩
]

private theorem mhnbReplayRows12_26_checked : mhnbReplayRows12_26.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_26_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_26 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_26_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
