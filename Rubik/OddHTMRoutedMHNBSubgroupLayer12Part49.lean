module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_49 : List RawMixedReplayRow := [
  ⟨⟨1362, 0, []⟩, ⟨1362, #v[((Nat.shiftLeft 1 9302)), 0, 0, 0, 0, ((Nat.shiftLeft 1 6356)), ((Nat.shiftLeft 1 37185)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22183)), 0, 0, 0, ((Nat.shiftLeft 1 37185)), 0, 0, ((Nat.shiftLeft 1 18169)), 0, 0], [⟨(some 1), 15762, 2, true, 326⟩, ⟨(some 8), 766, 0, false, 766⟩, ⟨(some 9), 33096, 12, false, 2378⟩], 0x20000010000000000080000000000000000000010000200000000000400⟩, 0⟩,
  ⟨⟨1364, 0, []⟩, ⟨1364, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39325)), 0, 0, 0, 0, ((Nat.shiftLeft 1 17867)), 0, 0, 0, 0, ((Nat.shiftLeft 1 26810)), 0, 0, 0, 0], [⟨(some 1), 15764, 11, false, 1172⟩, ⟨(some 2), 3761, 10, false, 2699⟩, ⟨(some 8), 765, 0, false, 765⟩], 0x4000000000000001000000000000040000000000000000000000000⟩, 0⟩,
  ⟨⟨1365, 0, []⟩, ⟨1365, #v[0, 0, 0, ((Nat.shiftLeft 1 36036)), 0, 0, ((Nat.shiftLeft 1 2209)), 0, 0, 0, 0, ((Nat.shiftLeft 1 10711)), 0, 0, 0, 0, ((Nat.shiftLeft 1 36036)), ((Nat.shiftLeft 1 30901)), 0, 0, 0, ((Nat.shiftLeft 1 2209)), 0, 0], [⟨(some 0), 1057, 0, false, 1057⟩, ⟨(some 4), 1947, 0, false, 1947⟩, ⟨(some 5), 21530, 4, true, 5348⟩, ⟨(some 8), 764, 0, false, 764⟩], 0x10000000000104000000000000400000000000000080000004000000000⟩, 0⟩,
  ⟨⟨1366, 0, []⟩, ⟨1366, #v[0, 0, ((Nat.shiftLeft 1 6331) ||| (Nat.shiftLeft 1 39362)), 0, 0, 0, ((Nat.shiftLeft 1 4972) ||| (Nat.shiftLeft 1 7408)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29136) ||| (Nat.shiftLeft 1 34620)), 0, 0, 0, ((Nat.shiftLeft 1 34232)), 0, 0], [⟨(some 0), 1061, 0, false, 1061⟩, ⟨(some 1), 15766, 11, false, 1160⟩, ⟨(some 9), 33100, 1, false, 7860⟩], 0x2000000000020100000000000000000000000000010100000000000800000⟩, 0⟩,
  ⟨⟨1367, 0, []⟩, ⟨1367, #v[0, 0, ((Nat.shiftLeft 1 2910)), ((Nat.shiftLeft 1 15885)), 0, ((Nat.shiftLeft 1 15885)), 0, 0, ((Nat.shiftLeft 1 15885)), 0, ((Nat.shiftLeft 1 15885)), ((Nat.shiftLeft 1 6586)), 0, 0, ((Nat.shiftLeft 1 15885)), 0, ((Nat.shiftLeft 1 15885)), 0, 0, 0, ((Nat.shiftLeft 1 15885)), 0, 0, 0], [⟨(some 3), 4364, 10, false, 2227⟩, ⟨(some 6), 26621, 4, true, 1265⟩, ⟨(some 8), 763, 0, false, 763⟩], 0x100000000001000004000000400040000800000000800010080000000⟩, 0⟩,
  ⟨⟨1374, 0, []⟩, ⟨1374, #v[((Nat.shiftLeft 1 7395) ||| (Nat.shiftLeft 1 25727)), 0, ((Nat.shiftLeft 1 38033)), 0, ((Nat.shiftLeft 1 3424) ||| (Nat.shiftLeft 1 12673) ||| (Nat.shiftLeft 1 28005)), 0, ((Nat.shiftLeft 1 28005)), ((Nat.shiftLeft 1 31867)), 0, ((Nat.shiftLeft 1 3424) ||| (Nat.shiftLeft 1 6335) ||| (Nat.shiftLeft 1 12673)), 0, 0, ((Nat.shiftLeft 1 12673) ||| (Nat.shiftLeft 1 28005)), 0, 0, ((Nat.shiftLeft 1 28005)), 0, ((Nat.shiftLeft 1 35099)), ((Nat.shiftLeft 1 6335) ||| (Nat.shiftLeft 1 12673)), 0, 0, ((Nat.shiftLeft 1 12673) ||| (Nat.shiftLeft 1 28005)), ((Nat.shiftLeft 1 31867)), ((Nat.shiftLeft 1 28005) ||| (Nat.shiftLeft 1 35099))], [⟨(some 0), 1049, 0, false, 1049⟩, ⟨(some 1), 15774, 11, false, 1038⟩, ⟨(some 8), 726, 9, false, 122⟩, ⟨(some 9), 33058, 6, false, 16292⟩], 0x4800030000000100100000400000006000002020004000080040600001000202⟩, 0⟩,
  ⟨⟨1377, 0, []⟩, ⟨1377, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1002)), 0, 0, ((Nat.shiftLeft 1 1002)), 0, 0, 0, 0], [⟨(some 3), 4381, 10, false, 1484⟩, ⟨(some 6), 26576, 8, true, 12572⟩], 0x1000000001000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1379, 0, []⟩, ⟨1379, #v[(decodePositions 4 0xa5dc0bbc40800001e6), (decodePositions 8 0x1367822914368382ee0034d20522000f380040), (decodePositions 11 0x26224468388b0f05ff0094700aef814b1028be03240063c000de), ((Nat.shiftLeft 1 21830) ||| (Nat.shiftLeft 1 31867) ||| (Nat.shiftLeft 1 35376)), ((Nat.shiftLeft 1 6761) ||| (Nat.shiftLeft 1 27020) ||| (Nat.shiftLeft 1 35397)), (decodePositions 8 0xfeea15518297704049080380bbc41355002e5), (decodePositions 13 0x988911a0e2274033d4057a405530094700a2f80c90018f00079c006f000c6), ((Nat.shiftLeft 1 2877)), ((Nat.shiftLeft 1 14830) ||| (Nat.shiftLeft 1 17266)), (decodePositions 5 0x8a45113a01741c177001a69), ((Nat.shiftLeft 1 4096) ||| (Nat.shiftLeft 1 17266)), (decodePositions 20 0x1367826ca04c4488b0f1148a227402f9e057a409de40fd601fa4038f104d22094700e4c015e8028be03240006f000c6), (decodePositions 4 0xaf480517c0648000c6), (decodePositions 5 0x7c7b06434088e4080000b3d), (decodePositions 5 0x7c7b0aa0014bb81778801e6), (decodePositions 7 0x229141c0502ee0034d2052c40a4400040), (decodePositions 4 0xa5dc100701778826aa), (decodePositions 7 0x22914313b83fd405dc0069a40a4400040), (decodePositions 5 0x8a4509de40ff500d3481488), ((Nat.shiftLeft 1 16412) ||| (Nat.shiftLeft 1 21230)), (decodePositions 4 0xaa8c10dc80f7801000), (decodePositions 12 0x136782622444e803f580701409a44128e015e8029620517c064800c78), (decodePositions 4 0xfeea1f1ec2aa3052ee), ((Nat.shiftLeft 1 5297) ||| (Nat.shiftLeft 1 22436))], [⟨(some 0), 1047, 10, true, 1043⟩, ⟨(some 1), 15779, 2, true, 1043⟩, ⟨(some 2), 3776, 6, false, 878⟩, ⟨(some 4), 1987, 0, false, 1987⟩, ⟨(some 5), 21599, 9, false, 6401⟩, ⟨(some 7), 6385, 12, true, 3507⟩], 0x10580a30682401b01310a28c4a0b40082d8080300440104381414024003813048⟩, 0⟩
]

private theorem mhnbReplayRows12_49_checked : mhnbReplayRows12_49.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_49_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_49 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_49_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
