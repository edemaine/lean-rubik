module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_109 : List RawMixedReplayRow := [
  ⟨⟨6415, 0, []⟩, ⟨6415, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38299)), 0, 0, ((Nat.shiftLeft 1 17451)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 852)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 7031, 7, false, 6309⟩, ⟨(some 7), 26545, 5, true, 7650⟩], 0x1000000000000000000000000002000000002000000000000⟩, 0⟩,
  ⟨⟨6419, 0, []⟩, ⟨6419, #v[0, 0, 0, ((Nat.shiftLeft 1 27005)), 0, ((Nat.shiftLeft 1 26773) ||| (Nat.shiftLeft 1 27817)), 0, 0, ((Nat.shiftLeft 1 39725)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21748)), ((Nat.shiftLeft 1 39725)), 0, ((Nat.shiftLeft 1 28609)), 0, 0, 0, ((Nat.shiftLeft 1 17967)), 0, ((Nat.shiftLeft 1 9282)), 0], [⟨(some 0), 6087, 0, false, 6087⟩, ⟨(some 1), 10747, 2, true, 803⟩, ⟨(some 9), 7857, 14, false, 7677⟩], 0x10004000000000000400100002000000000004000000000100080000000000⟩, 0⟩,
  ⟨⟨6420, 0, []⟩, ⟨6420, #v[0, ((Nat.shiftLeft 1 22052)), 0, ((Nat.shiftLeft 1 21098)), 0, 0, 0, 0, ((Nat.shiftLeft 1 834)), ((Nat.shiftLeft 1 29197)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9766)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10744, 2, true, 928⟩, ⟨(some 4), 7024, 14, true, 5801⟩, ⟨(some 5), 1433, 0, false, 1433⟩], 0x8000000000000000020400000000000004000020000⟩, 0⟩,
  ⟨⟨6421, 0, []⟩, ⟨6421, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14714)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13999)), 0, 0, 0, 0], [⟨(some 1), 10745, 2, true, 1413⟩, ⟨(some 9), 7848, 14, false, 2378⟩], 0x80000000000000000000000002000000000000000000000000000⟩, 0⟩,
  ⟨⟨6424, 0, []⟩, ⟨6424, #v[0, ((Nat.shiftLeft 1 10001)), 0, 0, ((Nat.shiftLeft 1 10001)), ((Nat.shiftLeft 1 5545)), ((Nat.shiftLeft 1 15128) ||| (Nat.shiftLeft 1 39980)), 0, ((Nat.shiftLeft 1 5545)), ((Nat.shiftLeft 1 10001)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10001)), ((Nat.shiftLeft 1 5545)), 0, ((Nat.shiftLeft 1 28700)), 0, 0, ((Nat.shiftLeft 1 15128)), 0, ((Nat.shiftLeft 1 10001) ||| (Nat.shiftLeft 1 15128))], [⟨(some 4), 7020, 6, false, 1430⟩, ⟨(some 5), 1430, 0, false, 1430⟩, ⟨(some 8), 36016, 1, false, 760⟩], 0x40000100000000800020004000000000000000102000001810004000000010000⟩, 0⟩,
  ⟨⟨6425, 0, []⟩, ⟨6425, #v[0, 0, 0, ((Nat.shiftLeft 1 28743) ||| (Nat.shiftLeft 1 31506)), 0, ((Nat.shiftLeft 1 18784)), 0, 0, 0, ((Nat.shiftLeft 1 13522)), ((Nat.shiftLeft 1 2946) ||| (Nat.shiftLeft 1 4738) ||| (Nat.shiftLeft 1 18721)), 0, 0, ((Nat.shiftLeft 1 2946)), ((Nat.shiftLeft 1 6733)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29358)), 0, 0, 0, 0], [⟨(some 0), 6078, 9, true, 2331⟩, ⟨(some 1), 10741, 2, false, 785⟩, ⟨(some 3), 9418, 14, true, 335⟩, ⟨(some 4), 7021, 5, false, 6075⟩, ⟨(some 8), 36017, 1, false, 765⟩], 0x4000000000000001001000000888080000000000100000c00000000⟩, 0⟩,
  ⟨⟨6428, 0, []⟩, ⟨6428, #v[0, 0, 0, ((Nat.shiftLeft 1 19689)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18606)), ((Nat.shiftLeft 1 26306)), ((Nat.shiftLeft 1 23647)), 0, ((Nat.shiftLeft 1 19689)), 0, 0, ((Nat.shiftLeft 1 26306))], [⟨(some 0), 6072, 6, false, 2211⟩, ⟨(some 3), 9426, 7, true, 188⟩, ⟨(some 4), 7017, 5, false, 6279⟩, ⟨(some 5), 1419, 4, true, 305⟩, ⟨(some 6), 21512, 8, false, 6428⟩], 0x100000000200000080804000000000000000000000000000000000004000000000⟩, 0⟩,
  ⟨⟨6431, 0, []⟩, ⟨6431, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23403)), 0, ((Nat.shiftLeft 1 23403)), 0, 0, ((Nat.shiftLeft 1 23403)), 0, 0, ((Nat.shiftLeft 1 23403)), 0, ((Nat.shiftLeft 1 21288)), ((Nat.shiftLeft 1 739) ||| (Nat.shiftLeft 1 16235) ||| (Nat.shiftLeft 1 23403)), 0, 0, ((Nat.shiftLeft 1 23403)), 0, ((Nat.shiftLeft 1 5343)), 0, 0], [⟨(some 2), 8822, 6, false, 1233⟩, ⟨(some 3), 9430, 14, false, 225⟩, ⟨(some 4), 7015, 0, false, 7015⟩, ⟨(some 5), 1417, 8, true, 197⟩, ⟨(some 7), 26563, 5, true, 7654⟩], 0x200000100000016004000010000000040000000400000800000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_109_checked : mhnbReplayRows12_109.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_109_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_109 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_109_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
