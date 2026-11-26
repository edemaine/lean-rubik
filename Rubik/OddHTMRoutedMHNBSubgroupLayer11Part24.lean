module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_24 : List RawMixedReplayRow := [
  ⟨⟨1411, 0, []⟩, ⟨1411, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29733)), 0, 0, 0], [⟨(some 2), 3828, 3, true, 1945⟩], 0x80000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1414, 0, []⟩, ⟨1414, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3689)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 815, 0, false, 815⟩], 0x2000000000000000000000000⟩, 0⟩,
  ⟨⟨1427, 0, []⟩, ⟨1427, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18308)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 33031, 7, true, 6211⟩], 0x20000000000000000⟩, 0⟩,
  ⟨⟨1428, 0, []⟩, ⟨1428, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1253)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 6423, 6, false, 6309⟩], 0x200000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1436, 0, []⟩, ⟨1436, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17317)), 0], [⟨(some 0), 984, 9, false, 38⟩], 0x8000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨1449, 0, []⟩, ⟨1449, #v[((Nat.shiftLeft 1 18783)), 0, ((Nat.shiftLeft 1 33166)), 0, (decodePositions 5 0x74990e3a417c702f568436a), ((Nat.shiftLeft 1 9511)), (decodePositions 7 0x20d643a4c85ead0b23a0d4440d0a014ac), 0, 0, (decodePositions 5 0x83590f5a61e94831f683511), ((Nat.shiftLeft 1 1273) ||| (Nat.shiftLeft 1 2703) ||| (Nat.shiftLeft 1 4715)), (decodePositions 8 0x1357824994483384d49086d40eafc1c038022c), ((Nat.shiftLeft 1 13585) ||| (Nat.shiftLeft 1 39097)), ((Nat.shiftLeft 1 18541)), ((Nat.shiftLeft 1 4715) ||| (Nat.shiftLeft 1 23395)), (decodePositions 8 0x13172241d041ac863ed09a920dfd41a8881817), ((Nat.shiftLeft 1 4715) ||| (Nat.shiftLeft 1 26246)), (decodePositions 6 0x3c38071e20c7da0f0881bfa81cc5), (decodePositions 4 0xf4a41cc4c37d0063ed), ((Nat.shiftLeft 1 18783) ||| (Nat.shiftLeft 1 32312)), ((Nat.shiftLeft 1 1273) ||| (Nat.shiftLeft 1 4715) ||| (Nat.shiftLeft 1 26246)), (decodePositions 8 0x106b21d2642f56856590700e0d44406f00022c), ((Nat.shiftLeft 1 23395) ||| (Nat.shiftLeft 1 26246) ||| (Nat.shiftLeft 1 32312)), (decodePositions 5 0x818e0e9321c7482f8e05ead)], [⟨(some 0), 1452, 0, false, 1452⟩, ⟨(some 1), 16689, 1, false, 5903⟩, ⟨(some 2), 1282, 0, false, 1282⟩, ⟨(some 3), 4281, 0, true, 1991⟩, ⟨(some 4), 4546, 5, false, 874⟩, ⟨(some 6), 26673, 13, true, 1991⟩, ⟨(some 7), 6531, 8, false, 874⟩, ⟨(some 8), 2996, 0, false, 2996⟩, ⟨(some 9), 31929, 5, false, 7408⟩], 0xc000a90300e44180b01102c0c0080820200c81b000000018084020200000800200⟩, 0⟩,
  ⟨⟨1452, 0, []⟩, ⟨1452, #v[(decodePositions 5 0x9a181239221f00270c00731), ((Nat.shiftLeft 1 3613) ||| (Nat.shiftLeft 1 14977) ||| (Nat.shiftLeft 1 22791)), ((Nat.shiftLeft 1 3613) ||| (Nat.shiftLeft 1 5245) ||| (Nat.shiftLeft 1 25014)), (decodePositions 14 0x4221875480dc8a1a5c030eb0594e02cfa057a40a5c81476028aa050e00980802bb), (decodePositions 4 0x5736051f4070e80020), (decodePositions 13 0x83680ea90187582ca70251d04a32059f40af4814b9028ec051540a1c01301), ((Nat.shiftLeft 1 11163)), ((Nat.shiftLeft 1 28714) ||| (Nat.shiftLeft 1 34752) ||| (Nat.shiftLeft 1 39650)), (decodePositions 12 0xea901875830a30594e0a1c2094380e548167d02bd2052e40a3b01455), 0, (decodePositions 5 0x9537120b62110c38150283a), ((Nat.shiftLeft 1 5245)), ((Nat.shiftLeft 1 5245)), (decodePositions 7 0x1b2542e1e0396d0512204ed8004500045), (decodePositions 9 0x69700c3ac16538128e8251904a1c057a40a3b01469), ((Nat.shiftLeft 1 25014)), 0, 0, 0, (decodePositions 6 0x49408905b1088604ed803a50008a), (decodePositions 5 0x84430b8781002c0c98002bb), 0, ((Nat.shiftLeft 1 69)), 0], [⟨(some 2), 1291, 0, false, 1291⟩, ⟨(some 4), 4555, 10, false, 1291⟩, ⟨(some 5), 21638, 9, false, 1291⟩, ⟨(some 6), 26676, 6, true, 2076⟩, ⟨(some 7), 6542, 6, false, 1291⟩, ⟨(some 8), 2992, 7, false, 1449⟩, ⟨(some 9), 31932, 6, false, 1449⟩], 0x100001682d00000000004192094020080120007201c010390220cd1182241c8⟩, 0⟩,
  ⟨⟨1473, 0, []⟩, ⟨1473, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2669)), 0], [⟨(some 2), 1235, 0, false, 1235⟩], 0x20000000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_24_checked : mhnbReplayRows11_24.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_24_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_24 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_24_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
