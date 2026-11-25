module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_43 : List RawMixedReplayRow := [
  ⟨⟨28032, 0, []⟩,
    ⟨28032, rawLanesWithFallback 28032 0 #v[((Nat.shiftLeft 1 166)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7195)), ((Nat.shiftLeft 1 38676)), 0, 0, 0, ((Nat.shiftLeft 1 38676)), 0, 0], [⟨(some 0), 34868, 2, false, 17612⟩, ⟨(some 3), 27360, 1, false, 672⟩, ⟨(some 5), 8598, 0, false, 8598⟩], 0x200000000002000200000000000000000000000000000000000000000010⟩,
    0⟩,
  ⟨⟨28048, 0, []⟩,
    ⟨28048, rawLanesWithFallback 28048 0 #v[0, 0, 0, (decodePositions 11 0x24b68495e06a3d0b6100e44c1ad5832f40399a06db80d6f014d2), ((Nat.shiftLeft 1 5438) ||| (Nat.shiftLeft 1 40169)), 0, 0, 0, ((Nat.shiftLeft 1 5430) ||| (Nat.shiftLeft 1 22306) ||| (Nat.shiftLeft 1 33661)), 0, 0, (decodePositions 4 0x1379e24b08437f86fe1), ((Nat.shiftLeft 1 5438) ||| (Nat.shiftLeft 1 13859) ||| (Nat.shiftLeft 1 40169)), 0, 0, ((Nat.shiftLeft 1 34559)), 0, 0, 0, (decodePositions 6 0x4e72882100fac01c52837f2815d7), 0, ((Nat.shiftLeft 1 33299)), (decodePositions 6 0x364106b6a061040be9c15fb02b96), 0], [⟨(some 1), 28039, 4, false, 7399⟩, ⟨(some 8), 17599, 3, true, 7412⟩, ⟨(some 9), 26575, 5, true, 7412⟩], 0x180100000c000000000040000000604c000000020000000000204c0000000000⟩,
    0⟩,
  ⟨⟨29424, 0, []⟩,
    ⟨29424, rawLanesWithFallback 29424 0 #v[0, (decodePositions 5 0x6362071100c5e406b000c3c), 0, ((Nat.shiftLeft 1 7147) ||| (Nat.shiftLeft 1 11462)), (decodePositions 16 0x139da26d043f0d86e280db9e18ee031b1060a0089a80c5e4149002119023ca04784062e00b50), ((Nat.shiftLeft 1 14614)), ((Nat.shiftLeft 1 3132) ||| (Nat.shiftLeft 1 3424) ||| (Nat.shiftLeft 1 17202)), 0, ((Nat.shiftLeft 1 14614) ||| (Nat.shiftLeft 1 28364)), (decodePositions 5 0x7a2e0dffe1861c1b490013e), (decodePositions 6 0x34fe0637c079420cd000fc280c40), ((Nat.shiftLeft 1 3024) ||| (Nat.shiftLeft 1 28200)), (decodePositions 13 0x9ced115b022a90371406dcf0c1400a480129b82119029700469c05e800b50), (decodePositions 5 0x6ecc0d3f818df009ec00d9b), (decodePositions 5 0x80c20fe461bb30166301beb), (decodePositions 9 0x9b4612e7824ca83d17057b8069200846405a800028), 0, (decodePositions 8 0xf45c1b8a019a08289404c3607ee40a5c0013e), (decodePositions 11 0x264a8454807e1b0dc501b73c3680858f107110094200a5c001f0), (decodePositions 5 0x9adf130aa2303445d8011a4), ((Nat.shiftLeft 1 28364)), (decodePositions 7 0x1cd5837ff863620c30e0da48061e0013e), (decodePositions 4 0x1211022ec03ee8012c0), (decodePositions 5 0x6e280c6c411350062e00b50)], [⟨(some 0), 33476, 2, false, 7412⟩, ⟨(some 1), 29431, 4, false, 7412⟩, ⟨(some 2), 29665, 9, false, 9294⟩, ⟨(some 3), 26676, 6, true, 2076⟩, ⟨(some 4), 26442, 6, false, 9294⟩, ⟨(some 5), 9294, 0, false, 9294⟩, ⟨(some 7), 24386, 10, false, 9294⟩, ⟨(some 8), 19231, 5, false, 7412⟩], 0x250490240080905a8bc0000940611613a200130900180000b00813a0100001f000⟩,
    0⟩,
  ⟨⟨39264, 0, []⟩,
    ⟨39264, rawLanesWithFallback 39264 0 #v[0, ((Nat.shiftLeft 1 5532) ||| (Nat.shiftLeft 1 21847) ||| (Nat.shiftLeft 1 39513)), 0, 0, ((Nat.shiftLeft 1 5532) ||| (Nat.shiftLeft 1 19065) ||| (Nat.shiftLeft 1 39513)), 0, ((Nat.shiftLeft 1 21847) ||| (Nat.shiftLeft 1 28302) ||| (Nat.shiftLeft 1 39513)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5532)), ((Nat.shiftLeft 1 12856) ||| (Nat.shiftLeft 1 39513)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 23636, 2, false, 8791⟩, ⟨(some 1), 39284, 4, false, 8791⟩, ⟨(some 2), 19833, 0, false, 19833⟩, ⟨(some 8), 8791, 0, false, 8791⟩, ⟨(some 9), 40015, 1, false, 8791⟩], 0x204010000000000018080020c00000105000⟩,
    0⟩
]

private theorem apcqiReplayRows9_43_checked : apcqiReplayRows9_43.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_43_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_43 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_43_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
