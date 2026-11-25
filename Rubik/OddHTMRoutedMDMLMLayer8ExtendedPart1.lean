module

public import Rubik.OddHTMRoutedMDMLMLayer7Extended
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseSupplement8_1 : List RawMixedReplayRow := [
  ⟨⟨3507, 0, []⟩, ⟨3507, #v[0, 0, 0, ((Nat.shiftLeft 1 26405)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 3507, 0, false, 3507⟩], 0x200000000⟩, 0⟩,
  ⟨⟨5167, 0, []⟩, ⟨5167, #v[0, 0, ((Nat.shiftLeft 1 37974)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29141)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29141)), ((Nat.shiftLeft 1 29141)), 0, 0, 0, ((Nat.shiftLeft 1 37974)), ((Nat.shiftLeft 1 29141)), 0, 0, 0, 0], [⟨(some 2), 5118, 9, false, 2281⟩, ⟨(some 3), 5622, 0, false, 5622⟩, ⟨(some 8), 40015, 1, false, 8791⟩], 0x4000200000000002008000000000000100000000000000004000000⟩, 0⟩,
  ⟨⟨5255, 0, []⟩, ⟨5255, #v[((Nat.shiftLeft 1 14032)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 5159, 13, false, 3023⟩], 0x8⟩, 0⟩,
  ⟨⟨5378, 0, []⟩, ⟨5378, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5879)), 0, 0, 0], [⟨(some 1), 11876, 6, true, 6797⟩], 0x40000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5425, 0, []⟩, ⟨5425, #v[0, ((Nat.shiftLeft 1 25017) ||| (Nat.shiftLeft 1 38478)), 0, 0, 0, ((Nat.shiftLeft 1 23632)), ((Nat.shiftLeft 1 25017) ||| (Nat.shiftLeft 1 30025) ||| (Nat.shiftLeft 1 33460)), 0, ((Nat.shiftLeft 1 23632)), 0, ((Nat.shiftLeft 1 23632)), ((Nat.shiftLeft 1 25017)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25017) ||| (Nat.shiftLeft 1 38478)), ((Nat.shiftLeft 1 25017)), ((Nat.shiftLeft 1 23632)), 0, ((Nat.shiftLeft 1 25017) ||| (Nat.shiftLeft 1 30025) ||| (Nat.shiftLeft 1 33460)), 0, 0], [⟨(some 0), 5637, 0, true, 5441⟩, ⟨(some 1), 11911, 5, true, 5441⟩, ⟨(some 3), 5441, 0, false, 5441⟩, ⟨(some 6), 23335, 5, false, 5441⟩, ⟨(some 8), 39751, 8, false, 9055⟩, ⟨(some 9), 9055, 0, false, 9055⟩], 0x10300002000a0100000000000000004040000800008180800000000201000⟩, 0⟩,
  ⟨⟨5441, 0, []⟩, ⟨5441, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37964)), 0, 0, ((Nat.shiftLeft 1 22048)), 0, 0, ((Nat.shiftLeft 1 39275)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 5441, 0, false, 5441⟩, ⟨(some 0), 5622, 0, false, 5622⟩, ⟨(some 4), 5432, 9, true, 1111⟩], 0x40000000020000000080000000000000⟩, 0⟩,
  ⟨⟨5622, 0, []⟩, ⟨5622, #v[0, ((Nat.shiftLeft 1 25014)), 0, 0, (decodePositions 4 0x1290c1d54c30db031ef), 0, ((Nat.shiftLeft 1 24410) ||| (Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 33041)), 0, 0, ((Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 30035)), 0, 0, ((Nat.shiftLeft 1 12783) ||| (Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 30035)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 33041)), 0, 0, 0, ((Nat.shiftLeft 1 25014)), 0, ((Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 30035))], [⟨(some 0), 5441, 0, false, 5441⟩, ⟨(some 1), 12103, 3, false, 5441⟩, ⟨(some 2), 5646, 1, false, 2281⟩, ⟨(some 3), 5167, 0, false, 5167⟩, ⟨(some 9), 9224, 6, false, 5441⟩], 0x4000010000000020800000000000002000000010000010300000200000001000⟩, 0⟩,
  ⟨⟨5821, 0, []⟩, ⟨5821, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21590)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7729, 0, false, 7729⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨5854, 0, []⟩, ⟨5854, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21086)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9238, 14, false, 6950⟩], 0x800000000000⟩, 0⟩,
  ⟨⟨5921, 0, []⟩, ⟨5921, #v[0, ((Nat.shiftLeft 1 24863)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24863)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 5921, 0, false, 5921⟩], 0x200000000000000000000000000000000000000800⟩, 0⟩,
  ⟨⟨5939, 0, []⟩, ⟨5939, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21472)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 5939, 0, false, 5939⟩], 0x100000000000⟩, 0⟩,
  ⟨⟨6040, 0, []⟩, ⟨6040, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4534)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 8973, 14, false, 6113⟩], 0x10000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6177, 0, []⟩, ⟨6177, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21400))], [⟨(some 2), 9082, 11, true, 6416⟩], 0x10000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6422, 0, []⟩, ⟨6422, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21016)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7853, 10, true, 7659⟩], 0x80000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6446, 0, []⟩, ⟨6446, #v[0, 0, ((Nat.shiftLeft 1 5075)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20291)), 0, 0, 0, 0, 0], [⟨(some 0), 6058, 14, false, 1197⟩, ⟨(some 1), 10775, 11, false, 2121⟩], 0x100000000000000000000000000000000000000000000800000⟩, 0⟩,
  ⟨⟨6611, 0, []⟩, ⟨6611, #v[0, 0, ((Nat.shiftLeft 1 39183)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39183)), 0, 0, 0, ((Nat.shiftLeft 1 39183)), 0, 0, ((Nat.shiftLeft 1 39183)), 0, 0, 0, 0, 0], [⟨(some 2), 5840, 6, true, 1312⟩, ⟨(some 4), 9968, 15, true, 1312⟩, ⟨(some 8), 38875, 2, true, 5441⟩], 0x800000001000000000400000000000000000000000080000000⟩, 0⟩,
  ⟨⟨6615, 0, []⟩, ⟨6615, #v[((Nat.shiftLeft 1 3856)), 0, ((Nat.shiftLeft 1 27940) ||| (Nat.shiftLeft 1 27959) ||| (Nat.shiftLeft 1 34945)), 0, (decodePositions 5 0x9962132222641044408882f), 0, 0, ((Nat.shiftLeft 1 18972)), 0, ((Nat.shiftLeft 1 34945)), 0, ((Nat.shiftLeft 1 27940) ||| (Nat.shiftLeft 1 34945)), ((Nat.shiftLeft 1 23627) ||| (Nat.shiftLeft 1 27940) ||| (Nat.shiftLeft 1 34945)), ((Nat.shiftLeft 1 3856)), 0, ((Nat.shiftLeft 1 27940) ||| (Nat.shiftLeft 1 34945)), 0, 0, ((Nat.shiftLeft 1 27940) ||| (Nat.shiftLeft 1 34945)), ((Nat.shiftLeft 1 3856) ||| (Nat.shiftLeft 1 18972)), ((Nat.shiftLeft 1 29437) ||| (Nat.shiftLeft 1 34963) ||| (Nat.shiftLeft 1 37885)), 0, 0, ((Nat.shiftLeft 1 27940) ||| (Nat.shiftLeft 1 39172))], [⟨(some 0), 6611, 0, false, 6611⟩, ⟨(some 1), 10935, 3, false, 6611⟩, ⟨(some 3), 9238, 14, false, 6950⟩, ⟨(some 8), 38870, 1, false, 6987⟩, ⟨(some 9), 6987, 0, false, 6987⟩], 0x404000004044008080000040400100202404000010000200000000600180800010⟩, 0⟩,
  ⟨⟨6620, 0, []⟩, ⟨6620, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23047))], [⟨(some 0), 6600, 8, false, 11⟩], 0x4000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6797, 0, []⟩, ⟨6797, #v[0, 0, ((Nat.shiftLeft 1 20429)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13353)), 0, 0, 0, 0, 0, 0], [⟨(some 3), 8903, 1, true, 3767⟩, ⟨(some 4), 9626, 11, true, 9066⟩], 0x800000000000000000000000000000000000000008000000⟩, 0⟩,
  ⟨⟨6950, 0, []⟩, ⟨6950, #v[0, ((Nat.shiftLeft 1 25025)), ((Nat.shiftLeft 1 25009)), 0, (decodePositions 5 0x990f110521b4bc369105caf), 0, 0, 0, 0, ((Nat.shiftLeft 1 23714) ||| (Nat.shiftLeft 1 27951) ||| (Nat.shiftLeft 1 34857)), 0, 0, (decodePositions 6 0x441486d2f0da561b4882e5785cab), 0, 0, ((Nat.shiftLeft 1 34857)), 0, ((Nat.shiftLeft 1 34857)), 0, 0, 0, ((Nat.shiftLeft 1 34869)), 0, (decodePositions 5 0x99121321622248444588829)], [⟨(some 0), 6994, 7, true, 5441⟩, ⟨(some 1), 11270, 6, true, 5441⟩, ⟨(some 8), 38342, 3, false, 6955⟩], 0xc001000000000000100000400000006000000030000000000000600001001000⟩, 0⟩,
  ⟨⟨6955, 0, []⟩, ⟨6955, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 24228)), 0, ((Nat.shiftLeft 1 24228)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24228)), 0, ((Nat.shiftLeft 1 24228))], [⟨(some 0), 6987, 0, false, 6987⟩], 0x4000010000000000000000000000000000000000000000080000200000000000⟩, 0⟩,
  ⟨⟨7136, 0, []⟩, ⟨7136, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21010)), 0, 0, 0, 0, 0], [⟨(some 1), 11456, 11, false, 6814⟩], 0x100000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7756, 0, []⟩, ⟨7756, #v[0, 0, 0, ((Nat.shiftLeft 1 22985)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 7203, 13, false, 202⟩], 0x4000000000⟩, 0⟩,
  ⟨⟨7882, 0, []⟩, ⟨7882, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33641)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12919, 12, false, 7397⟩], 0x8000000000000000000000000000000⟩, 0⟩
]

theorem mdmlmPhaseSupplement8_1_checked : mdmlmPhaseSupplement8_1.all (fun row => row.check mdmlmPhaseLayer7Extended) = true := by
  decide +kernel

theorem mdmlmPhaseSupplement8_1_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseSupplement8_1 c).Sound 8 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer7Extended_sound mdmlmPhaseSupplement8_1_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
