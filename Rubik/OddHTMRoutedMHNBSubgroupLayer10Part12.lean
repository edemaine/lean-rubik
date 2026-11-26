module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer9
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows10_12 : List RawMixedReplayRow := [
  ⟨⟨5854, 0, []⟩, ⟨5854, #v[((Nat.shiftLeft 1 17474) ||| (Nat.shiftLeft 1 32027)), 0, 0, ((Nat.shiftLeft 1 16116) ||| (Nat.shiftLeft 1 27213) ||| (Nat.shiftLeft 1 32089)), 0, ((Nat.shiftLeft 1 18374)), 0, (decodePositions 4 0x11d00119a0181580e2a), ((Nat.shiftLeft 1 18374) ||| (Nat.shiftLeft 1 18862) ||| (Nat.shiftLeft 1 20323)), (decodePositions 4 0xd51c177482ea103438), 0, 0, ((Nat.shiftLeft 1 3634)), 0, ((Nat.shiftLeft 1 8684) ||| (Nat.shiftLeft 1 23051) ||| (Nat.shiftLeft 1 23964)), ((Nat.shiftLeft 1 12461) ||| (Nat.shiftLeft 1 16190) ||| (Nat.shiftLeft 1 31243)), (decodePositions 6 0x46d307df70e13a1865822ba0393a), 0, (decodePositions 5 0x74dd08f6c11abc174680641), ((Nat.shiftLeft 1 32548)), ((Nat.shiftLeft 1 3626)), 0, (decodePositions 5 0x98080f85c1779025ac849ae), ((Nat.shiftLeft 1 11917) ||| (Nat.shiftLeft 1 12051) ||| (Nat.shiftLeft 1 13368))], [⟨(some 0), 5813, 4, true, 1987⟩, ⟨(some 1), 10294, 2, true, 1987⟩, ⟨(some 2), 9238, 14, false, 6950⟩, ⟨(some 3), 9982, 14, true, 1291⟩, ⟨(some 4), 6615, 0, false, 6615⟩, ⟨(some 5), 1050, 0, false, 1050⟩, ⟨(some 6), 21330, 2, true, 9294⟩, ⟨(some 7), 26010, 8, false, 17882⟩, ⟨(some 8), 36695, 8, true, 6401⟩, ⟨(some 9), 7725, 11, true, 6401⟩], 0xa006980001004103000620414188000100000038022410000100000c800000000c⟩, 0⟩,
  ⟨⟨5903, 0, []⟩, ⟨5903, #v[((Nat.shiftLeft 1 32827)), ((Nat.shiftLeft 1 17927) ||| (Nat.shiftLeft 1 21049)), 0, 0, ((Nat.shiftLeft 1 6847)), ((Nat.shiftLeft 1 12333) ||| (Nat.shiftLeft 1 23451)), (decodePositions 4 0xfa780e1b00729008d2), 0, 0, ((Nat.shiftLeft 1 21049)), 0, 0, 0, (decodePositions 4 0xe64a14ef4190583019), 0, ((Nat.shiftLeft 1 6847)), ((Nat.shiftLeft 1 12679) ||| (Nat.shiftLeft 1 24296)), ((Nat.shiftLeft 1 21007)), 0, 0, ((Nat.shiftLeft 1 2191)), 0, 0, ((Nat.shiftLeft 1 2258) ||| (Nat.shiftLeft 1 32060))], [⟨(some 0), 5884, 5, false, 1449⟩, ⟨(some 1), 10103, 1, false, 1449⟩, ⟨(some 2), 8726, 9, false, 883⟩, ⟨(some 4), 7094, 8, true, 5854⟩, ⟨(some 5), 883, 0, false, 883⟩, ⟨(some 6), 21067, 1, true, 6310⟩, ⟨(some 7), 26059, 1, true, 5854⟩], 0x44000001000000008004801000050000000000020000001285004000000006040⟩, 0⟩,
  ⟨⟨5921, 0, []⟩, ⟨5921, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35915))], [⟨(some 8), 36396, 2, true, 9268⟩], 0x400000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5967, 0, []⟩, ⟨5967, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24861)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5939, 0, false, 5939⟩], 0x10000000000000000000000000⟩, 0⟩,
  ⟨⟨5997, 0, []⟩, ⟨5997, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23552)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7431, 15, false, 7167⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6040, 0, []⟩, ⟨6040, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21755)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29829))], [⟨(some 8), 36350, 15, true, 8818⟩], 0x400000000000008000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6093, 0, []⟩, ⟨6093, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20486)), 0, 0, 0], [⟨(some 1), 10414, 11, false, 2096⟩], 0x40000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6101, 0, []⟩, ⟨6101, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4280)), ((Nat.shiftLeft 1 4280)), 0, 0, 0, 0, 0], [⟨(some 3), 9644, 10, true, 6301⟩], 0x400800000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows10_12_checked : mhnbReplayRows10_12.all (fun row => row.checkFast mhnbPhaseLayer9) = true := by
  decide +kernel

theorem mhnbReplayRows10_12_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows10_12 c).Sound 10 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer9_sound mhnbReplayRows10_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
