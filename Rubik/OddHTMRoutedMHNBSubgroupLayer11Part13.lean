module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_13 : List RawMixedReplayRow := [
  ⟨⟨900, 0, []⟩, ⟨900, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19485)), 0, 0, ((Nat.shiftLeft 1 19485)), 0, ((Nat.shiftLeft 1 19485)), 0, 0, ((Nat.shiftLeft 1 14794)), ((Nat.shiftLeft 1 19485)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 19485)), 0, 0, 0], [⟨(some 4), 2107, 10, false, 1430⟩, ⟨(some 5), 21014, 9, false, 1430⟩], 0x200000000000000008010000000100000200000001000000000000000⟩, 0⟩,
  ⟨⟨925, 0, []⟩, ⟨925, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13139)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13139)), 0, 0, 0, 0], [⟨(some 3), 4818, 12, false, 961⟩, ⟨(some 6), 26113, 8, false, 2331⟩], 0x200000000000000040000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨928, 0, []⟩, ⟨928, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4872)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15328, 11, false, 1432⟩], 0x400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨929, 0, []⟩, ⟨929, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 304) ||| (Nat.shiftLeft 1 18992)), 0], [⟨(some 4), 2156, 0, false, 2156⟩, ⟨(some 6), 26117, 4, true, 1389⟩], 0x280000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨931, 0, []⟩, ⟨931, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37471)), 0, 0, 0], [⟨(some 0), 891, 4, true, 309⟩], 0x20000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨946, 0, []⟩, ⟨946, #v[(decodePositions 6 0x4662887020ecee1cd64382b05a02), ((Nat.shiftLeft 1 32024) ||| (Nat.shiftLeft 1 36378)), 0, ((Nat.shiftLeft 1 14109)), ((Nat.shiftLeft 1 28122) ||| (Nat.shiftLeft 1 33938)), ((Nat.shiftLeft 1 12071) ||| (Nat.shiftLeft 1 28401)), (decodePositions 5 0x820d0e5801528806d600b6c), ((Nat.shiftLeft 1 17850) ||| (Nat.shiftLeft 1 28401)), ((Nat.shiftLeft 1 28401)), ((Nat.shiftLeft 1 28122) ||| (Nat.shiftLeft 1 33938)), 0, 0, ((Nat.shiftLeft 1 28122)), ((Nat.shiftLeft 1 28401)), ((Nat.shiftLeft 1 17850)), 0, ((Nat.shiftLeft 1 32170)), 0, 0, ((Nat.shiftLeft 1 30327)), (decodePositions 7 0x1b03c33b985a7d08b740e3841c6b02f27), ((Nat.shiftLeft 1 28122)), (decodePositions 4 0xecee1c158377882f27), (decodePositions 5 0x8e1a0d83015288030180062)], [⟨(some 1), 15346, 5, false, 878⟩, ⟨(some 2), 3609, 13, false, 33⟩, ⟨(some 3), 4882, 10, false, 3094⟩, ⟨(some 4), 2121, 0, false, 2121⟩, ⟨(some 5), 21118, 5, false, 2121⟩, ⟨(some 6), 26142, 14, false, 3094⟩, ⟨(some 7), 5976, 8, false, 33⟩, ⟨(some 8), 1138, 0, false, 1138⟩, ⟨(some 9), 32622, 1, true, 7729⟩], 0xc09181002600400000004000008200010000000484008819121009004000102728⟩, 0⟩,
  ⟨⟨950, 0, []⟩, ⟨950, #v[((Nat.shiftLeft 1 23209)), ((Nat.shiftLeft 1 13663) ||| (Nat.shiftLeft 1 14136)), ((Nat.shiftLeft 1 2099) ||| (Nat.shiftLeft 1 3500) ||| (Nat.shiftLeft 1 38993)), 0, 0, ((Nat.shiftLeft 1 30634)), ((Nat.shiftLeft 1 12214)), 0, 0, 0, ((Nat.shiftLeft 1 33309)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9646))], [⟨(some 0), 874, 0, false, 874⟩, ⟨(some 1), 15350, 11, false, 1282⟩, ⟨(some 4), 2135, 10, false, 1385⟩, ⟨(some 8), 1142, 0, false, 1142⟩, ⟨(some 9), 32633, 4, false, 6119⟩], 0x400000000000000000000000000000000001000000000010001000000001a01400⟩, 0⟩,
  ⟨⟨955, 0, []⟩, ⟨955, #v[0, ((Nat.shiftLeft 1 10186)), 0, ((Nat.shiftLeft 1 12676)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10186)), 0, 0, ((Nat.shiftLeft 1 15017)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10186))], [⟨(some 0), 867, 0, false, 867⟩, ⟨(some 5), 21101, 4, false, 5387⟩, ⟨(some 8), 1147, 0, false, 1147⟩], 0x4000000000000000000040000000002000000000000000000000008000001000⟩, 0⟩
]

private theorem mhnbReplayRows11_13_checked : mhnbReplayRows11_13.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_13_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_13 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_13_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
