module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_16 : List RawMixedReplayRow := [
  ⟨⟨7397, 0, []⟩, ⟨7397, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24828)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9550, 5, false, 2721⟩], 0x10000000000000000000000000⟩, 0⟩,
  ⟨⟨7408, 0, []⟩, ⟨7408, #v[((Nat.shiftLeft 1 40174)), 0, 0, 0, 0, ((Nat.shiftLeft 1 9550)), 0, ((Nat.shiftLeft 1 12422)), 0, ((Nat.shiftLeft 1 9432)), 0, 0, ((Nat.shiftLeft 1 40146)), 0, 0, 0, 0, 0, 0, 0, 0, 0, (decodePositions 4 0x1204c235d00e4f001f1), 0], [⟨(some 1), 12316, 0, false, 12316⟩, ⟨(some 8), 37879, 6, false, 7412⟩, ⟨(some 9), 5884, 5, false, 1449⟩], 0x1810000000000000000000000000400000000020004000020000000000000004⟩, 0⟩,
  ⟨⟨7412, 0, []⟩, ⟨7412, #v[0, 0, ((Nat.shiftLeft 1 34372) ||| (Nat.shiftLeft 1 36582)), (decodePositions 5 0x2e6402ac4050e0099300d65), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22778)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2041)), 0, ((Nat.shiftLeft 1 21321))], [⟨(some 0), 9528, 4, false, 2996⟩, ⟨(some 1), 12335, 6, false, 7408⟩, ⟨(some 4), 7913, 0, false, 7913⟩, ⟨(some 8), 37872, 1, false, 29424⟩, ⟨(some 9), 5903, 0, false, 5903⟩], 0x400000200000000000000800000000000000000000000000000000c0500800000⟩, 0⟩,
  ⟨⟨7628, 0, []⟩, ⟨7628, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12922)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 7666, 14, true, 1353⟩], 0x100000000000000000000000⟩, 0⟩,
  ⟨⟨7647, 0, []⟩, ⟨7647, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23606)), 0, 0, 0, 0, 0, 0], [⟨(some 4), 7630, 5, true, 1355⟩], 0x1000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7652, 0, []⟩, ⟨7652, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7827)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 7569, 15, true, 3407⟩], 0x4000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7729, 0, []⟩, ⟨7729, #v[(decodePositions 5 0x740a0a6c2140c415e880da3), ((Nat.shiftLeft 1 21325)), 0, 0, ((Nat.shiftLeft 1 2682)), 0, ((Nat.shiftLeft 1 21325)), 0, ((Nat.shiftLeft 1 24761)), ((Nat.shiftLeft 1 21325)), ((Nat.shiftLeft 1 11217) ||| (Nat.shiftLeft 1 13994)), 0, 0, ((Nat.shiftLeft 1 24761)), 0, 0, 0, ((Nat.shiftLeft 1 21325)), 0, 0, ((Nat.shiftLeft 1 11217) ||| (Nat.shiftLeft 1 13994) ||| (Nat.shiftLeft 1 20529)), ((Nat.shiftLeft 1 21325)), 0, ((Nat.shiftLeft 1 7707))], [⟨(some 1), 12777, 14, true, 7169⟩, ⟨(some 2), 7853, 10, true, 7659⟩, ⟨(some 3), 7370, 6, false, 1039⟩, ⟨(some 4), 7252, 7, true, 202⟩, ⟨(some 5), 3409, 4, true, 202⟩, ⟨(some 6), 20671, 2, false, 1039⟩, ⟨(some 8), 37939, 1, true, 2638⟩], 0x80004002800000008000000000020000000a0080040002000000400000008248⟩, 0⟩,
  ⟨⟨7751, 0, []⟩, ⟨7751, #v[0, 0, 0, ((Nat.shiftLeft 1 13563)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 28603, 11, false, 7659⟩], 0x20000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_16_checked : mhnbReplayRows10_16.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_16_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_16 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_16_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
