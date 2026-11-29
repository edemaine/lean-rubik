module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_2 : List RawMixedReplayRow := [
  ⟨⟨46, 0, []⟩, ⟨46, #v[((Nat.shiftLeft 1 28481) ||| (Nat.shiftLeft 1 30883)), 0, 0, 0, ((Nat.shiftLeft 1 30930)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17658)), 0, 0, 0, 0, 0], [⟨(some 0), 101, 10, false, 51⟩, ⟨(some 1), 15886, 5, true, 1148⟩, ⟨(some 9), 30526, 2, false, 1292⟩], 0x10000000000000000000000000000000000000000200000000006⟩, 0⟩,
  ⟨⟨47, 0, []⟩, ⟨47, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21578)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21578) ||| (Nat.shiftLeft 1 26070)), ((Nat.shiftLeft 1 16894)), 0, 0, 0, 0], [⟨(some 2), 506, 0, true, 386⟩, ⟨(some 3), 644, 0, true, 356⟩, ⟨(some 7), 7987, 13, false, 950⟩], 0x2000600000000000000000000000040000000000000000000000000⟩, 0⟩,
  ⟨⟨49, 0, []⟩, ⟨49, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 1738)), 0, ((Nat.shiftLeft 1 35642)), 0, 0, ((Nat.shiftLeft 1 27408)), 0, ((Nat.shiftLeft 1 10005) ||| (Nat.shiftLeft 1 22908)), ((Nat.shiftLeft 1 26899)), 0, 0, ((Nat.shiftLeft 1 26899) ||| (Nat.shiftLeft 1 38645)), 0, ((Nat.shiftLeft 1 6630) ||| (Nat.shiftLeft 1 39546)), 0, 0, 0, ((Nat.shiftLeft 1 15919) ||| (Nat.shiftLeft 1 26899)), 0, ((Nat.shiftLeft 1 15919) ||| (Nat.shiftLeft 1 26899))], [⟨(some 0), 93, 0, true, 65⟩, ⟨(some 2), 530, 4, true, 162⟩, ⟨(some 4), 172, 4, true, 91⟩, ⟨(some 5), 22351, 13, false, 1999⟩], 0x4400011000000000140000c000000040050000100000001000004000000000000⟩, 0⟩,
  ⟨⟨50, 0, []⟩, ⟨50, #v[((Nat.shiftLeft 1 25902)), 0, ((Nat.shiftLeft 1 31668)), ((Nat.shiftLeft 1 18083) ||| (Nat.shiftLeft 1 25902)), ((Nat.shiftLeft 1 31668)), ((Nat.shiftLeft 1 25902)), ((Nat.shiftLeft 1 40106)), ((Nat.shiftLeft 1 25902)), ((Nat.shiftLeft 1 12844) ||| (Nat.shiftLeft 1 18083) ||| (Nat.shiftLeft 1 36421)), 0, ((Nat.shiftLeft 1 4143) ||| (Nat.shiftLeft 1 25902)), 0, 0, ((Nat.shiftLeft 1 25902) ||| (Nat.shiftLeft 1 26194)), ((Nat.shiftLeft 1 25902)), 0, ((Nat.shiftLeft 1 26194)), 0, 0, ((Nat.shiftLeft 1 18083) ||| (Nat.shiftLeft 1 30485)), ((Nat.shiftLeft 1 12844)), 0, ((Nat.shiftLeft 1 12844) ||| (Nat.shiftLeft 1 26194)), ((Nat.shiftLeft 1 20720))], [⟨(some 0), 90, 0, false, 90⟩, ⟨(some 3), 648, 4, false, 90⟩, ⟨(some 4), 169, 11, true, 145⟩, ⟨(some 5), 22352, 9, true, 955⟩, ⟨(some 6), 27410, 13, false, 1410⟩, ⟨(some 9), 30530, 6, false, 1340⟩], 0x800108000200600000000200000801000000048000a00041000102004408000002⟩, 0⟩,
  ⟨⟨51, 0, []⟩, ⟨51, #v[((Nat.shiftLeft 1 4855) ||| (Nat.shiftLeft 1 26170) ||| (Nat.shiftLeft 1 28834)), ((Nat.shiftLeft 1 33923)), 0, 0, 0, ((Nat.shiftLeft 1 28834)), 0, ((Nat.shiftLeft 1 28266)), 0, 0, ((Nat.shiftLeft 1 10531) ||| (Nat.shiftLeft 1 26170)), ((Nat.shiftLeft 1 15921)), 0, ((Nat.shiftLeft 1 26170)), 0, ((Nat.shiftLeft 1 15921)), ((Nat.shiftLeft 1 26170)), 0, ((Nat.shiftLeft 1 6983) ||| (Nat.shiftLeft 1 9598)), ((Nat.shiftLeft 1 10531)), 0, 0, 0, ((Nat.shiftLeft 1 9598))], [⟨(some 0), 91, 0, false, 91⟩, ⟨(some 1), 15891, 8, false, 884⟩, ⟨(some 3), 649, 4, false, 210⟩, ⟨(some 6), 27411, 13, false, 1402⟩, ⟨(some 8), 4323, 10, false, 46⟩, ⟨(some 9), 30531, 2, true, 956⟩], 0x20000000000092000000440000002000400010000008000000200000000100006⟩, 0⟩,
  ⟨⟨60, 0, []⟩, ⟨60, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7200)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 179, 0, false, 179⟩], 0x10000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨62, 0, []⟩, ⟨62, #v[0, 0, 0, ((Nat.shiftLeft 1 3246)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3246)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 30542, 6, false, 1089⟩], 0x4000000000000080000000000⟩, 0⟩,
  ⟨⟨64, 0, []⟩, ⟨64, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 440)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29344)), 0, ((Nat.shiftLeft 1 5580)), 0, 0, ((Nat.shiftLeft 1 1618)), ((Nat.shiftLeft 1 440)), 0, 0], [⟨(some 3), 659, 11, false, 327⟩, ⟨(some 6), 27424, 13, false, 1408⟩, ⟨(some 8), 4336, 13, false, 64⟩, ⟨(some 9), 30544, 2, true, 849⟩], 0x84000000004000040000000000000000000000002000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_2_checked : mhnbReplayRows12_2.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_2_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_2 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
