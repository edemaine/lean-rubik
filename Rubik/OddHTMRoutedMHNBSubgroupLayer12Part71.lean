module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_71 : List RawMixedReplayRow := [
  ⟨⟨2267, 0, []⟩, ⟨2267, #v[0, 0, ((Nat.shiftLeft 1 35071)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35071)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1972)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 35071)), 0, ((Nat.shiftLeft 1 35071))], [⟨(some 0), 4359, 10, false, 1485⟩, ⟨(some 1), 17627, 8, false, 7775⟩], 0x8000020000000000000000400000000000000020000000000000000001000000⟩, 0⟩,
  ⟨⟨2287, 0, []⟩, ⟨2287, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16025)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17431, 5, false, 5201⟩], 0x8000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2289, 0, []⟩, ⟨2289, #v[0, ((Nat.shiftLeft 1 6551)), ((Nat.shiftLeft 1 28461)), ((Nat.shiftLeft 1 28503)), ((Nat.shiftLeft 1 6551)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6551)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6551)), 0, 0, ((Nat.shiftLeft 1 937)), 0, ((Nat.shiftLeft 1 3783))], [⟨(some 0), 4452, 12, false, 828⟩, ⟨(some 2), 2242, 13, true, 2213⟩, ⟨(some 4), 2770, 15, false, 1362⟩, ⟨(some 5), 23169, 13, true, 5495⟩], 0x80000100000000080000000000000002000000000000000000000201008001000⟩, 0⟩,
  ⟨⟨2291, 0, []⟩, ⟨2291, #v[0, 0, 0, ((Nat.shiftLeft 1 39146)), 0, 0, 0, 0, ((Nat.shiftLeft 1 21988)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25005)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5370)), 0, 0], [⟨(some 0), 4455, 10, false, 1966⟩, ⟨(some 1), 17435, 14, false, 7019⟩, ⟨(some 8), 2575, 0, false, 2575⟩], 0x20000000000000200000000000000000000020000000000040000000000⟩, 0⟩,
  ⟨⟨2300, 0, []⟩, ⟨2300, #v[0, ((Nat.shiftLeft 1 695) ||| (Nat.shiftLeft 1 19836) ||| (Nat.shiftLeft 1 35238)), ((Nat.shiftLeft 1 12179)), ((Nat.shiftLeft 1 32655)), 0, ((Nat.shiftLeft 1 21683)), 0, ((Nat.shiftLeft 1 32655)), 0, ((Nat.shiftLeft 1 31506)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18754)), ((Nat.shiftLeft 1 33264)), 0, 0, 0, 0, ((Nat.shiftLeft 1 2143)), 0, 0], [⟨(some 0), 4440, 8, false, 49⟩, ⟨(some 1), 17444, 13, false, 11732⟩, ⟨(some 8), 2570, 9, true, 1158⟩, ⟨(some 9), 31124, 1, true, 6092⟩], 0x2000000000000020000800000000000002000000040000100000401002000⟩, 0⟩,
  ⟨⟨2301, 0, []⟩, ⟨2301, #v[((Nat.shiftLeft 1 11403) ||| (Nat.shiftLeft 1 11834) ||| (Nat.shiftLeft 1 19295)), ((Nat.shiftLeft 1 4236) ||| (Nat.shiftLeft 1 40061)), 0, ((Nat.shiftLeft 1 11403) ||| (Nat.shiftLeft 1 13250) ||| (Nat.shiftLeft 1 31490)), ((Nat.shiftLeft 1 18261) ||| (Nat.shiftLeft 1 24670)), (decodePositions 5 0x9a1a0f6040c570164580c47), ((Nat.shiftLeft 1 2823) ||| (Nat.shiftLeft 1 7455)), 0, (decodePositions 7 0x235c83d81077a00ac7a12d7c25320060f), ((Nat.shiftLeft 1 40061)), 0, ((Nat.shiftLeft 1 18261)), ((Nat.shiftLeft 1 30152) ||| (Nat.shiftLeft 1 32069)), (decodePositions 5 0x9a1a0ef40118f019e100c47), 0, (decodePositions 4 0x1390a2266c3e3680fc2), 0, ((Nat.shiftLeft 1 4236) ||| (Nat.shiftLeft 1 21046) ||| (Nat.shiftLeft 1 40061)), ((Nat.shiftLeft 1 2414)), (decodePositions 4 0x10a6c1ec083bd006d73), ((Nat.shiftLeft 1 12636)), (decodePositions 4 0x1390a271f44db285236), 0, 0], [⟨(some 0), 4441, 3, false, 145⟩, ⟨(some 1), 17445, 14, false, 6785⟩, ⟨(some 2), 2248, 0, false, 2248⟩, ⟨(some 3), 2752, 10, false, 867⟩, ⟨(some 4), 2776, 10, false, 2068⟩, ⟨(some 5), 23181, 1, true, 5349⟩, ⟨(some 7), 5180, 0, false, 5180⟩, ⟨(some 8), 2571, 0, true, 2381⟩, ⟨(some 9), 31125, 1, true, 6213⟩], 0x28420060010281000018002830140800000420e00082185120e000000500e⟩, 0⟩,
  ⟨⟨2303, 0, []⟩, ⟨2303, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 36383)), 0, ((Nat.shiftLeft 1 38621)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 10545)), 0, 0, 0, 0, 0], [⟨(some 1), 17447, 9, false, 6185⟩, ⟨(some 5), 23183, 1, true, 5495⟩], 0x100000000000000000000000000000001000004000000000000⟩, 0⟩,
  ⟨⟨2331, 0, []⟩, ⟨2331, #v[((Nat.shiftLeft 1 5239) ||| (Nat.shiftLeft 1 28993) ||| (Nat.shiftLeft 1 38356)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8734) ||| (Nat.shiftLeft 1 22523) ||| (Nat.shiftLeft 1 38356)), ((Nat.shiftLeft 1 28293)), ((Nat.shiftLeft 1 23926)), 0, ((Nat.shiftLeft 1 7894)), ((Nat.shiftLeft 1 29335)), 0, 0, ((Nat.shiftLeft 1 21747)), 0, 0], [⟨(some 0), 4531, 12, false, 1411⟩, ⟨(some 1), 17457, 9, true, 6093⟩, ⟨(some 8), 2541, 0, false, 2541⟩, ⟨(some 9), 31137, 5, false, 6441⟩], 0x1000000008000100000800b01000000000000000000000000000000000600⟩, 0⟩
]

private theorem mhnbReplayRows12_71_checked : mhnbReplayRows12_71.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_71_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_71 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_71_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
