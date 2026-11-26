module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_1 : List RawMixedReplayRow := [
  ⟨⟨288, 0, []⟩, ⟨288, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9180) ||| (Nat.shiftLeft 1 22967)), 0, ((Nat.shiftLeft 1 40206)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4560, 10, false, 738⟩, ⟨(some 9), 30288, 2, false, 738⟩], 0x4000018000000000000000000⟩, 0⟩,
  ⟨⟨299, 0, []⟩, ⟨299, #v[(decodePositions 4 0x129b21d5f00e4980bf5), (decodePositions 8 0x12cf8243702dc4058c6078f604e08099d803d3), ((Nat.shiftLeft 1 2912)), ((Nat.shiftLeft 1 7315) ||| (Nat.shiftLeft 1 29449)), (decodePositions 13 0x957912a9824ecc42f2868f50d1e016e20289b026e304c600479005b000171), ((Nat.shiftLeft 1 8540)), (decodePositions 10 0x4abc885e50b72c16e202c6303ebd0431804e0809aa011e4), (decodePositions 5 0x88bb1067a096e4123902052), 0, (decodePositions 9 0x7a640dc1218868268f0433f0321e04d50099d80d52), ((Nat.shiftLeft 1 20875) ||| (Nat.shiftLeft 1 29449) ||| (Nat.shiftLeft 1 36285)), ((Nat.shiftLeft 1 3318) ||| (Nat.shiftLeft 1 22963)), ((Nat.shiftLeft 1 4057)), 0, ((Nat.shiftLeft 1 7315) ||| (Nat.shiftLeft 1 8274)), ((Nat.shiftLeft 1 3318)), (decodePositions 7 0x24848419e8757c0df1e08a8c0e4980bf5), (decodePositions 4 0x136cc26698099a803d3), 0, ((Nat.shiftLeft 1 6290) ||| (Nat.shiftLeft 1 8274)), (decodePositions 6 0x37c7839de048e408a8c102900bf5), (decodePositions 6 0x4db3059b307d7a0643c095f80cf6), ((Nat.shiftLeft 1 20138)), ((Nat.shiftLeft 1 14112))], [⟨(some 0), 687, 11, true, 471⟩, ⟨(some 1), 16139, 10, true, 6117⟩, ⟨(some 2), 288, 0, false, 288⟩, ⟨(some 3), 303, 11, false, 299⟩, ⟨(some 4), 308, 0, false, 308⟩, ⟨(some 5), 22709, 0, true, 6987⟩, ⟨(some 6), 27659, 5, true, 7169⟩, ⟨(some 7), 8309, 2, false, 6955⟩, ⟨(some 8), 4571, 10, true, 946⟩, ⟨(some 9), 30299, 2, true, 1138⟩], 0x8102411682000001304880008000200800083230002c12080864224100318048⟩, 0⟩,
  ⟨⟨308, 0, []⟩, ⟨308, #v[((Nat.shiftLeft 1 3594)), ((Nat.shiftLeft 1 22567)), 0, ((Nat.shiftLeft 1 3594) ||| (Nat.shiftLeft 1 18651) ||| (Nat.shiftLeft 1 25427)), 0, 0, 0, ((Nat.shiftLeft 1 3594) ||| (Nat.shiftLeft 1 18651)), 0, 0, ((Nat.shiftLeft 1 3594) ||| (Nat.shiftLeft 1 18651) ||| (Nat.shiftLeft 1 25427)), 0, 0, 0, ((Nat.shiftLeft 1 3594) ||| (Nat.shiftLeft 1 25427)), 0, ((Nat.shiftLeft 1 3594) ||| (Nat.shiftLeft 1 18651)), 0, 0, ((Nat.shiftLeft 1 3594) ||| (Nat.shiftLeft 1 25427)), ((Nat.shiftLeft 1 3594)), 0, 0, 0], [⟨(some 3), 288, 0, false, 288⟩, ⟨(some 6), 27668, 1, false, 16532⟩, ⟨(some 8), 4580, 10, true, 1386⟩, ⟨(some 9), 30308, 2, true, 1386⟩], 0x8080000000010001000000000018000000010000000000c0000100010⟩, 0⟩,
  ⟨⟨384, 0, []⟩, ⟨384, #v[0, 0, ((Nat.shiftLeft 1 38810)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 400, 0, false, 400⟩], 0x4000000⟩, 0⟩,
  ⟨⟨386, 0, []⟩, ⟨386, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25665)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4472, 10, false, 3452⟩], 0x40000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨400, 0, []⟩, ⟨400, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1250)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 30665, 2, false, 1991⟩], 0x20000000000000000⟩, 0⟩,
  ⟨⟨471, 0, []⟩, ⟨471, #v[((Nat.shiftLeft 1 26405) ||| (Nat.shiftLeft 1 27929) ||| (Nat.shiftLeft 1 32536)), ((Nat.shiftLeft 1 20061)), 0, ((Nat.shiftLeft 1 26405)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8844) ||| (Nat.shiftLeft 1 31636)), 0, ((Nat.shiftLeft 1 26405)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20061)), 0, 0, ((Nat.shiftLeft 1 26405)), 0, 0, 0], [⟨(some 2), 383, 11, false, 33⟩, ⟨(some 3), 414, 9, false, 150⟩, ⟨(some 4), 439, 0, true, 343⟩, ⟨(some 6), 27831, 12, false, 7911⟩, ⟨(some 7), 8269, 2, false, 7397⟩], 0x800000000400000000000000000040000a00000000000002000080010⟩, 0⟩,
  ⟨⟨672, 0, []⟩, ⟨672, #v[((Nat.shiftLeft 1 33217)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13104)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 8598, 0, false, 8598⟩, ⟨(some 8), 4994, 4, false, 308⟩], 0x80000000000000000000000000000000000200⟩, 0⟩
]

private theorem mhnbReplayRows10_1_checked : mhnbReplayRows10_1.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_1_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_1 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
