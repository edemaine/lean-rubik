module

public import Rubik.OddHTMRoutedMDMLMLayer7Extended
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mdmlmPhaseSupplement8_2 : List RawMixedReplayRow := [
  ⟨⟨7907, 0, []⟩, ⟨7907, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 21920)), 0, ((Nat.shiftLeft 1 21092)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21920) ||| (Nat.shiftLeft 1 39758)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 9639, 0, false, 9639⟩, ⟨(some 9), 6390, 5, true, 2587⟩], 0x2000000000000010000000200000000000⟩, 0⟩,
  ⟨⟨8819, 0, []⟩, ⟨8819, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24620)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6416, 0, false, 6416⟩], 0x1000000000000000⟩, 0⟩,
  ⟨⟨9055, 0, []⟩, ⟨9055, #v[0, ((Nat.shiftLeft 1 39276)), ((Nat.shiftLeft 1 39275) ||| (Nat.shiftLeft 1 39276)), 0, 0, 0, ((Nat.shiftLeft 1 34850)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39276)), 0, ((Nat.shiftLeft 1 34850)), ((Nat.shiftLeft 1 29137)), 0, 0, ((Nat.shiftLeft 1 39276)), 0, 0], [⟨(some 2), 9798, 8, true, 9294⟩, ⟨(some 6), 24027, 1, false, 6950⟩, ⟨(some 8), 39006, 1, false, 5425⟩, ⟨(some 9), 5425, 0, false, 5425⟩], 0x2000000002000400080000000000000000000000008000000000180200000⟩, 0⟩,
  ⟨⟨9066, 0, []⟩, ⟨9066, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17478)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 5446, 5, true, 1111⟩], 0x8000000000000000000000⟩, 0⟩,
  ⟨⟨9294, 0, []⟩, ⟨9294, #v[0, ((Nat.shiftLeft 1 29297)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25179)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27509)), 0, ((Nat.shiftLeft 1 23312) ||| (Nat.shiftLeft 1 28978) ||| (Nat.shiftLeft 1 29002)), ((Nat.shiftLeft 1 23312)), 0, 0, ((Nat.shiftLeft 1 25179)), 0, 0], [⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 2), 9535, 0, false, 9535⟩, ⟨(some 3), 6542, 6, false, 1291⟩, ⟨(some 4), 6310, 0, false, 6310⟩], 0x100000000081800000400000000000000000000000200000000000004000⟩, 0⟩,
  ⟨⟨11536, 0, []⟩, ⟨11536, #v[0, 0, 0, ((Nat.shiftLeft 1 33766)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33766)), (decodePositions 5 0x938911cc220ab430d4847b5), ((Nat.shiftLeft 1 33766)), 0, 0, ((Nat.shiftLeft 1 33766)), 0, 0, 0, ((Nat.shiftLeft 1 18490)), 0, 0, 0, ((Nat.shiftLeft 1 18490) ||| (Nat.shiftLeft 1 29426) ||| (Nat.shiftLeft 1 33458)), 0, (decodePositions 7 0x2519c49c488e611055a1c79c30d4847b5)], [⟨(some 0), 11527, 3, false, 5176⟩, ⟨(some 1), 5176, 0, false, 5176⟩, ⟨(some 2), 31533, 1, false, 11705⟩, ⟨(some 3), 39568, 1, false, 11920⟩, ⟨(some 6), 11920, 0, false, 11920⟩, ⟨(some 8), 13068, 2, false, 5176⟩, ⟨(some 9), 22084, 4, false, 5176⟩], 0xc003020000000000200000000040000000020030800000000000002000000000⟩, 0⟩,
  ⟨⟨11540, 0, []⟩, ⟨11540, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25457)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25457))], [⟨(some 0), 11520, 3, false, 16⟩], 0x4000000000000000000000000000000004000000000000000000000000000000⟩, 0⟩,
  ⟨⟨11920, 0, []⟩, ⟨11920, #v[0, ((Nat.shiftLeft 1 29430) ||| (Nat.shiftLeft 1 33462)), 0, 0, ((Nat.shiftLeft 1 33462)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29430) ||| (Nat.shiftLeft 1 34959)), 0, ((Nat.shiftLeft 1 24419)), ((Nat.shiftLeft 1 29430)), 0, 0, 0, 0, ((Nat.shiftLeft 1 34959)), 0, 0, 0, ((Nat.shiftLeft 1 29430) ||| (Nat.shiftLeft 1 33462) ||| (Nat.shiftLeft 1 34959)), 0, ((Nat.shiftLeft 1 33462))], [⟨(some 0), 12103, 3, false, 5441⟩, ⟨(some 6), 11536, 0, false, 11536⟩, ⟨(some 8), 13117, 2, false, 5441⟩, ⟨(some 9), 22013, 4, false, 5441⟩], 0x800003400000000004000000000000200004001400000000000040000000300000⟩, 0⟩,
  ⟨⟨12573, 0, []⟩, ⟨12573, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17417)), 0, 0, 0, ((Nat.shiftLeft 1 28501)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨none, 12573, 0, false, 12573⟩], 0x200000000002000000000000000000000000000000⟩, 0⟩,
  ⟨⟨12866, 0, []⟩, ⟨12866, #v[0, 0, 0, ((Nat.shiftLeft 1 40290)), 0, ((Nat.shiftLeft 1 40290)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 37478, 13, false, 1891⟩], 0x800002000000000⟩, 0⟩,
  ⟨⟨13708, 0, []⟩, ⟨13708, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3957)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 35079, 9, false, 13979⟩], 0x800000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨13727, 0, []⟩, ⟨13727, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28351)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 8804, 1, true, 7412⟩], 0x1000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨13979, 0, []⟩, ⟨13979, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 668)), 0, 0, 0, ((Nat.shiftLeft 1 668)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 16148, 0, false, 16148⟩], 0x4000000000040000000000000000000000000000000⟩, 0⟩,
  ⟨⟨17731, 0, []⟩, ⟨17731, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13600)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 27555, 13, false, 7882⟩], 0x4000000000000000000000⟩, 0⟩,
  ⟨⟨17882, 0, []⟩, ⟨17882, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 10818)), ((Nat.shiftLeft 1 15135)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6485)), 0, ((Nat.shiftLeft 1 10818)), 0, ((Nat.shiftLeft 1 6485)), 0, ((Nat.shiftLeft 1 15135) ||| (Nat.shiftLeft 1 16686)), ((Nat.shiftLeft 1 7336))], [⟨(some 0), 19698, 12, false, 1386⟩, ⟨(some 1), 2780, 10, false, 1386⟩, ⟨(some 8), 27668, 1, false, 16532⟩], 0x8808000020000100000200000000000000000000000000010000400000000000⟩, 0⟩,
  ⟨⟨19361, 0, []⟩, ⟨19361, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 20125)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20125))], [⟨(some 2), 14564, 1, true, 7124⟩, ⟨(some 3), 31709, 7, true, 1120⟩], 0x10000000000000000000000000000000000000000000000000001000000000000⟩, 0⟩,
  ⟨⟨19682, 0, []⟩, ⟨19682, #v[0, 0, ((Nat.shiftLeft 1 1572) ||| (Nat.shiftLeft 1 5059) ||| (Nat.shiftLeft 1 16564)), 0, ((Nat.shiftLeft 1 16564)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1572)), 0, ((Nat.shiftLeft 1 6584)), ((Nat.shiftLeft 1 1572)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1572) ||| (Nat.shiftLeft 1 5059) ||| (Nat.shiftLeft 1 16564)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16564))], [⟨(some 0), 17898, 12, true, 1386⟩, ⟨(some 1), 4580, 10, true, 1386⟩, ⟨(some 6), 20108, 0, false, 20108⟩], 0x4000000000000180000000000000004100000020000000000000200001800000⟩, 0⟩,
  ⟨⟨19833, 0, []⟩, ⟨19833, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12439)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 39264, 0, false, 39264⟩], 0x100000000000000000000000000⟩, 0⟩,
  ⟨⟨20108, 0, []⟩, ⟨20108, #v[0, 0, ((Nat.shiftLeft 1 10294)), 0, ((Nat.shiftLeft 1 17540)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15956) ||| (Nat.shiftLeft 1 17540)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16460)), 0, 0], [⟨(some 2), 11705, 0, false, 11705⟩, ⟨(some 3), 31026, 8, false, 19682⟩, ⟨(some 4), 39417, 9, false, 19833⟩, ⟨(some 5), 19677, 9, false, 11705⟩, ⟨(some 9), 20088, 5, false, 2252⟩], 0x80000000000000000000000000000000140000000000004000100000000⟩, 0⟩,
  ⟨⟨28032, 0, []⟩, ⟨28032, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22519)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8623)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 17612, 0, false, 17612⟩], 0x100000000000002000000000000000000000000⟩, 0⟩,
  ⟨⟨39264, 0, []⟩, ⟨39264, #v[0, 0, 0, ((Nat.shiftLeft 1 29144) ||| (Nat.shiftLeft 1 34867)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23619)), 0, ((Nat.shiftLeft 1 23619)), 0, 0, ((Nat.shiftLeft 1 29144)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34867)), 0], [⟨(some 0), 23636, 2, false, 8791⟩, ⟨(some 6), 39568, 1, false, 11920⟩, ⟨(some 9), 40015, 1, false, 8791⟩], 0x8000000000000000000000040000000008000020000000000080400000000⟩, 0⟩
]

theorem mdmlmPhaseSupplement8_2_checked : mdmlmPhaseSupplement8_2.all (fun row => row.check mdmlmPhaseLayer7Extended) = true := by
  decide +kernel

theorem mdmlmPhaseSupplement8_2_sound : ∀ c, (savedRawMixedLayer mdmlmPhaseSupplement8_2 c).Sound 8 c :=
  savedRawMixedLayer_sound mdmlmPhaseLayer7Extended_sound mdmlmPhaseSupplement8_2_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
