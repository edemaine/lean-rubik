module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_129 : List RawMixedReplayRow := [
  ⟨⟨8156, 0, []⟩, ⟨8156, #v[((Nat.shiftLeft 1 13670)), ((Nat.shiftLeft 1 9986) ||| (Nat.shiftLeft 1 15999)), ((Nat.shiftLeft 1 15999) ||| (Nat.shiftLeft 1 19898)), ((Nat.shiftLeft 1 20290)), ((Nat.shiftLeft 1 15999) ||| (Nat.shiftLeft 1 19898)), ((Nat.shiftLeft 1 5155)), 0, ((Nat.shiftLeft 1 5126) ||| (Nat.shiftLeft 1 5155) ||| (Nat.shiftLeft 1 39197)), (decodePositions 5 0x4a7806acc0cc680a1180dc5), 0, 0, ((Nat.shiftLeft 1 19898)), ((Nat.shiftLeft 1 9986) ||| (Nat.shiftLeft 1 15999)), 0, 0, ((Nat.shiftLeft 1 19898)), (decodePositions 5 0x72d6094f00d5980a1181406), 0, ((Nat.shiftLeft 1 15999) ||| (Nat.shiftLeft 1 19898)), ((Nat.shiftLeft 1 5155)), 0, ((Nat.shiftLeft 1 15999) ||| (Nat.shiftLeft 1 19898)), ((Nat.shiftLeft 1 13670)), ((Nat.shiftLeft 1 15999) ||| (Nat.shiftLeft 1 19898))], [⟨(some 0), 8784, 6, true, 2996⟩, ⟨(some 1), 13065, 6, true, 7408⟩, ⟨(some 4), 8609, 12, true, 8565⟩, ⟨(some 5), 237, 11, true, 185⟩, ⟨(some 8), 37089, 1, false, 13727⟩], 0x440081100000811000006008000002400080000000600c0000104400809120002⟩, 0⟩,
  ⟨⟨8204, 0, []⟩, ⟨8204, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8716)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 7962, 14, false, 343⟩], 0x20000000000000000⟩, 0⟩,
  ⟨⟨8427, 0, []⟩, ⟨8427, #v[0, ((Nat.shiftLeft 1 11148) ||| (Nat.shiftLeft 1 24517)), ((Nat.shiftLeft 1 11148) ||| (Nat.shiftLeft 1 24517)), 0, ((Nat.shiftLeft 1 24517)), 0, ((Nat.shiftLeft 1 11148)), ((Nat.shiftLeft 1 9144)), 0, ((Nat.shiftLeft 1 11148) ||| (Nat.shiftLeft 1 24517)), 0, ((Nat.shiftLeft 1 7285)), ((Nat.shiftLeft 1 33867)), 0, ((Nat.shiftLeft 1 26365)), 0, 0, 0, (decodePositions 4 0x12a1e17f1415c600545), 0, 0, ((Nat.shiftLeft 1 24517)), 0, ((Nat.shiftLeft 1 11148) ||| (Nat.shiftLeft 1 24517))], [⟨(some 0), 9115, 15, false, 9029⟩, ⟨(some 1), 13477, 12, false, 5195⟩, ⟨(some 2), 8565, 0, false, 8565⟩, ⟨(some 7), 27897, 7, false, 8565⟩], 0x10000800000000200000000002000002008000800000104000010000042004000⟩, 0⟩,
  ⟨⟨8433, 0, []⟩, ⟨8433, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4252) ||| (Nat.shiftLeft 1 37419)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37419)), ((Nat.shiftLeft 1 4252)), 0, 0, 0, 0, 0], [⟨(some 1), 13465, 12, false, 5429⟩], 0x100200000000000000000000020000000000000000000000000⟩, 0⟩,
  ⟨⟨8560, 0, []⟩, ⟨8560, #v[0, 0, ((Nat.shiftLeft 1 17490) ||| (Nat.shiftLeft 1 27333) ||| (Nat.shiftLeft 1 30113)), 0, ((Nat.shiftLeft 1 27333) ||| (Nat.shiftLeft 1 30709)), 0, ((Nat.shiftLeft 1 16583) ||| (Nat.shiftLeft 1 27333) ||| (Nat.shiftLeft 1 30113)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30496)), 0, ((Nat.shiftLeft 1 27333) ||| (Nat.shiftLeft 1 30113)), 0, ((Nat.shiftLeft 1 27333)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 8085, 0, false, 8085⟩, ⟨(some 3), 7948, 7, true, 389⟩, ⟨(some 4), 8439, 2, false, 6153⟩, ⟨(some 5), 665, 11, false, 329⟩, ⟨(some 7), 28025, 4, false, 12929⟩, ⟨(some 9), 8623, 9, false, 7423⟩], 0x8000081000004000000000000000010a00011000150000000⟩, 0⟩,
  ⟨⟨8565, 0, []⟩, ⟨8565, #v[0, ((Nat.shiftLeft 1 17191) ||| (Nat.shiftLeft 1 18481)), ((Nat.shiftLeft 1 15573)), 0, ((Nat.shiftLeft 1 16853) ||| (Nat.shiftLeft 1 23298) ||| (Nat.shiftLeft 1 29126)), (decodePositions 4 0xd388145e0283e82870), ((Nat.shiftLeft 1 10098) ||| (Nat.shiftLeft 1 18481) ||| (Nat.shiftLeft 1 26837)), (decodePositions 5 0x5bc70b338141f40955802f9), ((Nat.shiftLeft 1 27076)), ((Nat.shiftLeft 1 8427)), 0, ((Nat.shiftLeft 1 36005)), ((Nat.shiftLeft 1 27738) ||| (Nat.shiftLeft 1 29126)), 0, (decodePositions 4 0xd388168942187812ab), 0, ((Nat.shiftLeft 1 4472) ||| (Nat.shiftLeft 1 17053) ||| (Nat.shiftLeft 1 37620)), 0, ((Nat.shiftLeft 1 17191)), ((Nat.shiftLeft 1 20605)), 0, ((Nat.shiftLeft 1 17191) ||| (Nat.shiftLeft 1 18481)), ((Nat.shiftLeft 1 3350) ||| (Nat.shiftLeft 1 4779) ||| (Nat.shiftLeft 1 20605)), ((Nat.shiftLeft 1 1005))], [⟨(some 0), 8977, 12, true, 3092⟩, ⟨(some 1), 13593, 15, true, 7913⟩, ⟨(some 8), 36866, 15, true, 13986⟩, ⟨(some 9), 8617, 4, true, 2743⟩], 0x8000180300000400800002000818000020080000100400c0180300600100003000⟩, 0⟩,
  ⟨⟨8789, 0, []⟩, ⟨8789, #v[0, ((Nat.shiftLeft 1 11679) ||| (Nat.shiftLeft 1 13914) ||| (Nat.shiftLeft 1 17001)), ((Nat.shiftLeft 1 14934)), 0, ((Nat.shiftLeft 1 15076) ||| (Nat.shiftLeft 1 17001)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11497) ||| (Nat.shiftLeft 1 31833)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10429) ||| (Nat.shiftLeft 1 31833)), 0, ((Nat.shiftLeft 1 17001)), ((Nat.shiftLeft 1 19740)), 0, 0, ((Nat.shiftLeft 1 14076)), 0, ((Nat.shiftLeft 1 11497) ||| (Nat.shiftLeft 1 31061) ||| (Nat.shiftLeft 1 31833))], [⟨(some 0), 8158, 14, true, 1233⟩, ⟨(some 1), 13721, 15, true, 7144⟩, ⟨(some 8), 39272, 12, false, 9043⟩, ⟨(some 9), 5165, 8, true, 847⟩], 0xc00001000000010000200040400000000000001000000000000020400080103000⟩, 0⟩,
  ⟨⟨8791, 0, []⟩, ⟨8791, #v[0, 0, ((Nat.shiftLeft 1 32250)), 0, 0, 0, ((Nat.shiftLeft 1 32250)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32250)), ((Nat.shiftLeft 1 32250)), 0, 0, 0, 0, 0], [⟨(some 3), 6994, 7, true, 5441⟩, ⟨(some 4), 6390, 5, true, 2587⟩, ⟨(some 6), 23955, 4, true, 5441⟩], 0x804000000000000000000000000000000400000000020000000⟩, 0⟩
]

private theorem mhnbReplayRows12_129_checked : mhnbReplayRows12_129.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_129_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_129 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_129_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
