module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_8 : List RawMixedReplayRow := [
  ⟨⟨401, 0, []⟩, ⟨401, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5798)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 392, 0, true, 326⟩], 0x8000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨432, 0, []⟩, ⟨432, #v[0, 0, 0, ((Nat.shiftLeft 1 28421)), 0, ((Nat.shiftLeft 1 28421)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28421)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4514, 4, false, 356⟩], 0x20000000000000000000000000000010000040000000000⟩, 0⟩,
  ⟨⟨448, 0, []⟩, ⟨448, #v[0, ((Nat.shiftLeft 1 16047)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 4523, 10, true, 2121⟩], 0x100000⟩, 0⟩,
  ⟨⟨451, 0, []⟩, ⟨451, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3878)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 477, 11, true, 449⟩], 0x40000000000000000000000000⟩, 0⟩,
  ⟨⟨455, 0, []⟩, ⟨455, #v[0, 0, ((Nat.shiftLeft 1 39415)), 0, 0, 0, ((Nat.shiftLeft 1 39415)), 0, 0, ((Nat.shiftLeft 1 39415)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39415)), 0, 0, 0, 0, 0], [⟨(some 3), 367, 11, false, 31⟩], 0x400000000000000000000000080000000400000000004000000⟩, 0⟩,
  ⟨⟨468, 0, []⟩, ⟨468, #v[0, 0, 0, ((Nat.shiftLeft 1 32625)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27828, 6, false, 5488⟩], 0x10000000000⟩, 0⟩,
  ⟨⟨470, 0, []⟩, ⟨470, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6563)), ((Nat.shiftLeft 1 297)), ((Nat.shiftLeft 1 35449)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 382, 11, false, 32⟩, ⟨(some 7), 8268, 15, false, 5254⟩], 0x2000200400000000000000⟩, 0⟩,
  ⟨⟨471, 0, []⟩, ⟨471, #v[((Nat.shiftLeft 1 4407) ||| (Nat.shiftLeft 1 31048) ||| (Nat.shiftLeft 1 31599)), (decodePositions 5 0x72d90e02218cbc2edd81723), 0, ((Nat.shiftLeft 1 3542)), 0, ((Nat.shiftLeft 1 3542)), 0, 0, 0, 0, 0, 0, (decodePositions 4 0xe02218cbc134f00aa4), (decodePositions 5 0x5cef0a2280feb0165e00dd6), 0, ((Nat.shiftLeft 1 39482)), 0, (decodePositions 5 0x72d90e02e176ec144a81070), 0, 0, (decodePositions 4 0xf3d01e52039d980dd6), ((Nat.shiftLeft 1 31549)), 0, 0], [⟨(some 0), 515, 11, false, 471⟩, ⟨(some 1), 16311, 15, false, 6117⟩, ⟨(some 2), 383, 11, false, 33⟩, ⟨(some 3), 414, 9, false, 150⟩, ⟨(some 4), 439, 0, true, 343⟩, ⟨(some 5), 22669, 3, false, 2121⟩, ⟨(some 7), 8269, 2, false, 7397⟩, ⟨(some 9), 30709, 11, true, 3507⟩], 0x8042000002910000080001740600000000000000000100000400020602a⟩, 0⟩
]

private theorem mhnbReplayRows11_8_checked : mhnbReplayRows11_8.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_8_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_8 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_8_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
