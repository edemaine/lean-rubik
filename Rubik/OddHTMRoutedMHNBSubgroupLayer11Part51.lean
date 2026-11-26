module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_51 : List RawMixedReplayRow := [
  ⟨⟨6157, 0, []⟩, ⟨6157, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38477)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 21157, 12, true, 2003⟩], 0x800000000000000000000000⟩, 0⟩,
  ⟨⟨6159, 0, []⟩, ⟨6159, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 38035)), 0, ((Nat.shiftLeft 1 29251)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29251)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31664)), 0, 0], [⟨(some 0), 6347, 0, false, 6347⟩, ⟨(some 8), 36156, 3, false, 1843⟩, ⟨(some 9), 7609, 9, false, 5383⟩], 0x2000000000000000000000000200000000000000008000000200000000000⟩, 0⟩,
  ⟨⟨6177, 0, []⟩, ⟨6177, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12952)), 0, 0], [⟨(some 9), 7647, 0, false, 7647⟩], 0x2000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6205, 0, []⟩, ⟨6205, #v[0, ((Nat.shiftLeft 1 20912)), 0, ((Nat.shiftLeft 1 12877)), ((Nat.shiftLeft 1 15883) ||| (Nat.shiftLeft 1 16450)), (decodePositions 5 0x921e0a69a0a10c04f0001cf), ((Nat.shiftLeft 1 38583)), 0, ((Nat.shiftLeft 1 3521)), ((Nat.shiftLeft 1 4915) ||| (Nat.shiftLeft 1 20458)), ((Nat.shiftLeft 1 463) ||| (Nat.shiftLeft 1 10307)), ((Nat.shiftLeft 1 9970) ||| (Nat.shiftLeft 1 11578) ||| (Nat.shiftLeft 1 39057)), ((Nat.shiftLeft 1 2535) ||| (Nat.shiftLeft 1 12019)), ((Nat.shiftLeft 1 3927) ||| (Nat.shiftLeft 1 18251) ||| (Nat.shiftLeft 1 37523)), ((Nat.shiftLeft 1 37523)), ((Nat.shiftLeft 1 9970) ||| (Nat.shiftLeft 1 12019)), 0, ((Nat.shiftLeft 1 38583)), ((Nat.shiftLeft 1 15883) ||| (Nat.shiftLeft 1 20912) ||| (Nat.shiftLeft 1 35068)), ((Nat.shiftLeft 1 3521) ||| (Nat.shiftLeft 1 3927) ||| (Nat.shiftLeft 1 18251)), 0, ((Nat.shiftLeft 1 12019) ||| (Nat.shiftLeft 1 39057)), 0, ((Nat.shiftLeft 1 20912))], [⟨(some 0), 6296, 6, false, 1383⟩, ⟨(some 1), 10521, 2, false, 1383⟩, ⟨(some 8), 36202, 1, true, 6205⟩, ⟨(some 9), 7587, 9, true, 6205⟩], 0x400003000c04018020000040110300600d800024000000130300400800001000⟩, 0⟩,
  ⟨⟨6213, 0, []⟩, ⟨6213, #v[0, ((Nat.shiftLeft 1 16698)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31811)), 0, 0, 0, ((Nat.shiftLeft 1 27279)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31811)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 31811)), 0, 0], [⟨(some 8), 36204, 3, true, 1885⟩, ⟨(some 9), 7607, 11, true, 6119⟩], 0x1000000000000000040000000000000800000000008000000000000200000⟩, 0⟩,
  ⟨⟨6214, 0, []⟩, ⟨6214, #v[0, 0, ((Nat.shiftLeft 1 20886)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9609)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6293, 8, false, 2073⟩, ⟨(some 8), 36206, 1, true, 6389⟩], 0x2000000000000000000800000⟩, 0⟩,
  ⟨⟨6223, 0, []⟩, ⟨6223, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24718)), 0, 0, 0], [⟨(some 4), 6927, 0, false, 6927⟩], 0x200000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6227, 0, []⟩, ⟨6227, #v[((Nat.shiftLeft 1 9937)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10421)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 10555, 11, false, 1947⟩, ⟨(some 2), 9012, 15, false, 389⟩], 0x4000000000000000000000000000000000004⟩, 0⟩
]

private theorem mhnbReplayRows11_51_checked : mhnbReplayRows11_51.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_51_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_51 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_51_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
