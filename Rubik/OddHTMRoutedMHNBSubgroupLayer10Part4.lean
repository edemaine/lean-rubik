module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_4 : List RawMixedReplayRow := [
  ⟨⟨1193, 0, []⟩, ⟨1193, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32329)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 853, 0, false, 853⟩], 0x40000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1197, 0, []⟩, ⟨1197, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3479)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35598)), ((Nat.shiftLeft 1 36642)), 0, ((Nat.shiftLeft 1 11941)), 0, 0, 0, 0], [⟨(some 0), 1225, 0, false, 1225⟩, ⟨(some 8), 848, 0, false, 848⟩, ⟨(some 9), 32876, 15, false, 6446⟩], 0x40010040000000000000000000000008000000000000000000000⟩, 0⟩,
  ⟨⟨1268, 0, []⟩, ⟨1268, #v[0, 0, 0, ((Nat.shiftLeft 1 3435)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3435)), 0], [⟨(some 0), 1152, 10, true, 318⟩], 0x8000000000000000000000000000000000000000000000000000400000000⟩, 0⟩,
  ⟨⟨1291, 0, []⟩, ⟨1291, #v[((Nat.shiftLeft 1 11382) ||| (Nat.shiftLeft 1 28362)), ((Nat.shiftLeft 1 8136) ||| (Nat.shiftLeft 1 37202)), ((Nat.shiftLeft 1 9692)), (decodePositions 7 0xfcbc1b7602f0105d7e0b97c0dcc81588), 0, ((Nat.shiftLeft 1 14133) ||| (Nat.shiftLeft 1 26082)), ((Nat.shiftLeft 1 7142) ||| (Nat.shiftLeft 1 37492)), ((Nat.shiftLeft 1 17724)), ((Nat.shiftLeft 1 26082)), 0, (decodePositions 4 0x1176221b0c202e03ae6), ((Nat.shiftLeft 1 16166)), ((Nat.shiftLeft 1 33961)), ((Nat.shiftLeft 1 3528)), (decodePositions 5 0x630d07e5e0bc040dcc80403), 0, ((Nat.shiftLeft 1 1412)), ((Nat.shiftLeft 1 6984)), 0, (decodePositions 4 0x10d86166a4232483ae6), 0, ((Nat.shiftLeft 1 33961)), ((Nat.shiftLeft 1 15078) ||| (Nat.shiftLeft 1 25848)), 0], [⟨(some 0), 1131, 4, true, 299⟩, ⟨(some 1), 15691, 2, true, 299⟩, ⟨(some 2), 4284, 0, true, 2076⟩, ⟨(some 3), 4555, 10, false, 1291⟩, ⟨(some 6), 26442, 6, false, 9294⟩, ⟨(some 7), 6310, 0, false, 6310⟩, ⟨(some 8), 1312, 0, false, 1312⟩, ⟨(some 9), 32922, 3, false, 1312⟩], 0x3008000c180010000200001802010005c10000100098004800080c80102002⟩, 0⟩,
  ⟨⟨1292, 0, []⟩, ⟨1292, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 36949))], [⟨(some 2), 4289, 0, true, 1845⟩], 0x10000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1303, 0, []⟩, ⟨1303, #v[0, ((Nat.shiftLeft 1 35433) ||| (Nat.shiftLeft 1 39771)), ((Nat.shiftLeft 1 35433) ||| (Nat.shiftLeft 1 39771)), ((Nat.shiftLeft 1 22475)), ((Nat.shiftLeft 1 3793)), 0, ((Nat.shiftLeft 1 32221)), 0, (decodePositions 5 0x94470ed2415f2c1864030bd), ((Nat.shiftLeft 1 32221)), 0, ((Nat.shiftLeft 1 31131) ||| (Nat.shiftLeft 1 34069)), ((Nat.shiftLeft 1 13853) ||| (Nat.shiftLeft 1 35433)), 0, ((Nat.shiftLeft 1 12822) ||| (Nat.shiftLeft 1 18993) ||| (Nat.shiftLeft 1 33730)), ((Nat.shiftLeft 1 19400) ||| (Nat.shiftLeft 1 35433) ||| (Nat.shiftLeft 1 39771)), 0, 0, ((Nat.shiftLeft 1 9851) ||| (Nat.shiftLeft 1 31131) ||| (Nat.shiftLeft 1 34069)), ((Nat.shiftLeft 1 30857)), 0, ((Nat.shiftLeft 1 6206) ||| (Nat.shiftLeft 1 35433)), (decodePositions 6 0x33c1057cb094620c320185e81a25), ((Nat.shiftLeft 1 19664) ||| (Nat.shiftLeft 1 35433) ||| (Nat.shiftLeft 1 38335))], [⟨(some 0), 1120, 0, false, 1120⟩, ⟨(some 1), 15703, 11, false, 1303⟩, ⟨(some 2), 4207, 15, false, 1182⟩, ⟨(some 3), 4446, 10, false, 3378⟩, ⟨(some 5), 21469, 12, true, 2361⟩, ⟨(some 7), 6339, 8, true, 2039⟩, ⟨(some 9), 32985, 15, false, 6401⟩], 0x291018800000800200000001011800008020000044060000200000800402004000⟩, 0⟩,
  ⟨⟨1312, 0, []⟩, ⟨1312, #v[((Nat.shiftLeft 1 7710) ||| (Nat.shiftLeft 1 22400)), 0, ((Nat.shiftLeft 1 3793)), (decodePositions 5 0x67d409e3e0dafc167880de8), 0, (decodePositions 11 0x2322c3bf3076af0d3b217fbc1b5f828ae0513a08a640f2c81e05), ((Nat.shiftLeft 1 17197)), (decodePositions 8 0x121c41a884219483e0e07a760e1f81b5f81e05), ((Nat.shiftLeft 1 20255) ||| (Nat.shiftLeft 1 30581)), 0, ((Nat.shiftLeft 1 14015)), 0, 0, (decodePositions 6 0x3510869d90af000f6ac1dac81e59), 0, 0, ((Nat.shiftLeft 1 22400)), 0, 0, (decodePositions 5 0x76af09e3e0dafc167881e1e), (decodePositions 7 0x243881f0703d3b0704e0dafc1b4c81e05), 0, (decodePositions 7 0x1dabc34ec836bf0515c0a2740f0f01e05), ((Nat.shiftLeft 1 26020) ||| (Nat.shiftLeft 1 38030))], [⟨(some 0), 1111, 0, false, 1111⟩, ⟨(some 1), 15712, 11, false, 1312⟩, ⟨(some 2), 4216, 15, false, 1828⟩, ⟨(some 3), 4461, 10, true, 1978⟩, ⟨(some 4), 1528, 0, false, 1528⟩, ⟨(some 5), 21461, 10, false, 5217⟩, ⟨(some 6), 26500, 4, false, 2587⟩, ⟨(some 7), 6346, 0, false, 6346⟩, ⟨(some 9), 32980, 6, true, 5854⟩], 0x482a80041213000000004000000070000010000004490c0128b0001a000800084⟩, 0⟩,
  ⟨⟨1353, 0, []⟩, ⟨1353, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25653)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 747, 0, false, 747⟩], 0x20000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_4_checked : mhnbReplayRows10_4.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_4_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_4 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_4_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
