module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows9_5 : List RawMixedReplayRow := [
  ⟨⟨6955, 0, []⟩, ⟨6955, #v[((Nat.shiftLeft 1 23336)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2867) ||| (Nat.shiftLeft 1 23303) ||| (Nat.shiftLeft 1 29266)), 0, 0, ((Nat.shiftLeft 1 2867) ||| (Nat.shiftLeft 1 23000) ||| (Nat.shiftLeft 1 25403)), 0, 0, 0, 0, ((Nat.shiftLeft 1 25394) ||| (Nat.shiftLeft 1 34021)), 0, 0, (decodePositions 5 0x936a0e0081b2c82dc2823cb), 0, 0, 0, ((Nat.shiftLeft 1 32326)), 0, ((Nat.shiftLeft 1 24950) ||| (Nat.shiftLeft 1 25394)), 0], [⟨(some 0), 6987, 0, false, 6987⟩, ⟨(some 1), 11275, 9, false, 6987⟩, ⟨(some 4), 9813, 10, true, 7169⟩, ⟨(some 8), 38347, 9, false, 6950⟩, ⟨(some 9), 6950, 0, false, 6950⟩], 0x8004000000000042600000001000000000002040000020200000000000002⟩, 0⟩,
  ⟨⟨6987, 0, []⟩, ⟨6987, #v[0, 0, 0, 0, (decodePositions 6 0x4b0389558107fa207fc3db600c78), 0, 0, ((Nat.shiftLeft 1 14324)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17251)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14324) ||| (Nat.shiftLeft 1 30663)), 0, 0, ((Nat.shiftLeft 1 21324))], [⟨(some 0), 6955, 0, false, 6955⟩, ⟨(some 1), 11307, 5, false, 6955⟩, ⟨(some 4), 9406, 7, true, 165⟩, ⟨(some 9), 6615, 0, false, 6615⟩], 0x4000004040000000000000001000000000000000008000000002200000000000⟩, 0⟩,
  ⟨⟨7169, 0, []⟩, ⟨7169, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14685)), 0, ((Nat.shiftLeft 1 27789) ||| (Nat.shiftLeft 1 29280)), 0, 0, 0, 0, ((Nat.shiftLeft 1 23318)), 0, 0], [⟨(some 0), 6774, 5, true, 299⟩, ⟨(some 8), 38610, 2, false, 9294⟩, ⟨(some 9), 7094, 8, true, 5854⟩], 0x10000000000020200100000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨7729, 0, []⟩, ⟨7729, #v[((Nat.shiftLeft 1 20674)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23572)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 12777, 14, true, 7169⟩, ⟨(some 2), 7853, 10, true, 7659⟩], 0x80000000000000000000004⟩, 0⟩,
  ⟨⟨7911, 0, []⟩, ⟨7911, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22890)), 0, 0, 0], [⟨(some 1), 12879, 4, false, 11733⟩], 0x40000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8152, 0, []⟩, ⟨8152, #v[0, ((Nat.shiftLeft 1 22568) ||| (Nat.shiftLeft 1 23088)), ((Nat.shiftLeft 1 23088)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17157) ||| (Nat.shiftLeft 1 23088) ||| (Nat.shiftLeft 1 29563)), 0, 0, ((Nat.shiftLeft 1 23088)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23088)), 0, ((Nat.shiftLeft 1 17157) ||| (Nat.shiftLeft 1 23088) ||| (Nat.shiftLeft 1 29563))], [⟨(some 5), 233, 11, true, 165⟩, ⟨(some 8), 37092, 1, false, 13708⟩, ⟨(some 9), 8143, 0, false, 8143⟩], 0xc00002000000000000000080000000600000000000000000000000000100220000⟩, 0⟩,
  ⟨⟨8204, 0, []⟩, ⟨8204, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14470))], [⟨(some 8), 36987, 13, true, 6814⟩], 0x400000000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨8598, 0, []⟩, ⟨8598, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13130)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 36935, 8, true, 6405⟩], 0x100000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows9_5_checked : mhnbReplayRows9_5.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem mhnbReplayRows9_5_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows9_5 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound mhnbReplayRows9_5_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
