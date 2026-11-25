module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_25 : List RawMixedReplayRow := [
  ⟨⟨5378, 0, []⟩,
    ⟨5378, rawLanesWithFallback 5378 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24350) ||| (Nat.shiftLeft 1 37646)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33519)), 0, ((Nat.shiftLeft 1 6023) ||| (Nat.shiftLeft 1 29917)), ((Nat.shiftLeft 1 14804) ||| (Nat.shiftLeft 1 22591) ||| (Nat.shiftLeft 1 37851)), 0, 0, 0, 0, ((Nat.shiftLeft 1 8235) ||| (Nat.shiftLeft 1 12279)), 0, 0, 0, 0], [⟨(some 0), 5682, 14, true, 1182⟩, ⟨(some 1), 11876, 6, true, 6797⟩, ⟨(some 7), 25664, 11, true, 1978⟩, ⟨(some 8), 39939, 0, true, 6797⟩, ⟨(some 9), 8738, 8, true, 1182⟩], 0x2080000000000040101000800000000000000000300000000000000⟩,
    0⟩,
  ⟨⟨5383, 0, []⟩,
    ⟨5383, rawLanesWithFallback 5383 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 21099)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 23497, 10, false, 5359⟩], 0x2000000000000000000⟩,
    0⟩,
  ⟨⟨5385, 0, []⟩,
    ⟨5385, rawLanesWithFallback 5385 0 #v[0, ((Nat.shiftLeft 1 31140)), ((Nat.shiftLeft 1 15995)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24889)), 0, 0, ((Nat.shiftLeft 1 15995) ||| (Nat.shiftLeft 1 31599)), 0, 0, 0, ((Nat.shiftLeft 1 21867)), 0, ((Nat.shiftLeft 1 31140)), 0, 0], [⟨(some 8), 39956, 0, true, 7124⟩, ⟨(some 9), 8745, 7, false, 2747⟩], 0x20000040000000000c0000000200000000000000000000000000080200000⟩,
    0⟩,
  ⟨⟨5392, 0, []⟩,
    ⟨5392, rawLanesWithFallback 5392 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 37748)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39167)), 0, 0, 0], [⟨(some 7), 25673, 2, false, 899⟩, ⟨(some 8), 39948, 12, true, 1867⟩], 0x1000000000000000000000000000000000000000000020000000000000⟩,
    0⟩,
  ⟨⟨5425, 0, []⟩,
    ⟨5425, rawLanesWithFallback 5425 0 #v[0, ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 7529)), ((Nat.shiftLeft 1 3435)), 0, ((Nat.shiftLeft 1 333) ||| (Nat.shiftLeft 1 14056) ||| (Nat.shiftLeft 1 31744)), 0, ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 7529)), 0, ((Nat.shiftLeft 1 14758)), 0, 0, ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 7529)), ((Nat.shiftLeft 1 669) ||| (Nat.shiftLeft 1 30784) ||| (Nat.shiftLeft 1 31744)), ((Nat.shiftLeft 1 14758) ||| (Nat.shiftLeft 1 15636)), ((Nat.shiftLeft 1 524)), ((Nat.shiftLeft 1 3435) ||| (Nat.shiftLeft 1 7529)), 0, ((Nat.shiftLeft 1 7529)), ((Nat.shiftLeft 1 3435)), ((Nat.shiftLeft 1 524)), 0, ((Nat.shiftLeft 1 7529)), 0, 0], [⟨(some 0), 5637, 0, true, 5441⟩, ⟨(some 1), 11911, 5, true, 5441⟩, ⟨(some 2), 5432, 9, true, 1111⟩, ⟨(some 3), 5441, 0, false, 5441⟩, ⟨(some 6), 23335, 5, false, 5441⟩, ⟨(some 7), 25495, 11, true, 1111⟩, ⟨(some 8), 39751, 8, false, 9055⟩], 0x800000100400400003040002206120000000040000280020200020081000⟩,
    0⟩,
  ⟨⟨5441, 0, []⟩,
    ⟨5441, rawLanesWithFallback 5441 0 #v[((Nat.shiftLeft 1 13532) ||| (Nat.shiftLeft 1 14204) ||| (Nat.shiftLeft 1 19931)), 0, ((Nat.shiftLeft 1 34751)), (decodePositions 5 0x714009b000c38812df001f2), ((Nat.shiftLeft 1 25522)), (decodePositions 6 0x4d5d051ae061c40b9e415f501559), 0, ((Nat.shiftLeft 1 12936)), 0, ((Nat.shiftLeft 1 25522) ||| (Nat.shiftLeft 1 27575)), (decodePositions 10 0x4d000933b0f5081b0dc2e3b85936093e60f1c81b53025be), 0, ((Nat.shiftLeft 1 38923)), (decodePositions 4 0x11a0c146b8177882bea), (decodePositions 10 0x4b7907a840b4d8164d82862049f3081560da98162a001f2), 0, ((Nat.shiftLeft 1 25394)), ((Nat.shiftLeft 1 35354)), 0, 0, ((Nat.shiftLeft 1 32582)), ((Nat.shiftLeft 1 35354)), 0, ((Nat.shiftLeft 1 39311) ||| (Nat.shiftLeft 1 40122))], [⟨(some 0), 5622, 0, false, 5622⟩, ⟨(some 1), 11920, 0, false, 11920⟩, ⟨(some 2), 5446, 5, true, 1111⟩, ⟨(some 3), 5425, 0, false, 5425⟩, ⟨(some 4), 5432, 9, true, 1111⟩, ⟨(some 6), 23344, 2, false, 6611⟩, ⟨(some 7), 25504, 11, true, 1312⟩, ⟨(some 8), 39760, 2, true, 6987⟩, ⟨(some 9), 9064, 10, true, 6987⟩], 0x300000080020000000800200149801010000838c00000040000300881408000402⟩,
    0⟩,
  ⟨⟨5487, 0, []⟩,
    ⟨5487, rawLanesWithFallback 5487 0 #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29510)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29510)), 0], [⟨(some 4), 5470, 5, true, 871⟩], 0x80000000000000000000000000000000000000000000001000000000000000⟩,
    0⟩,
  ⟨⟨5488, 0, []⟩,
    ⟨5488, rawLanesWithFallback 5488 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22168)), 0, 0, 0, 0, ((Nat.shiftLeft 1 22168)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 5575, 11, false, 5383⟩], 0x10000000000000200000000000⟩,
    0⟩,
  ⟨⟨5490, 0, []⟩,
    ⟨5490, rawLanesWithFallback 5490 0 #v[0, ((Nat.shiftLeft 1 1855) ||| (Nat.shiftLeft 1 20411)), (decodePositions 4 0x128d8151fc26318091f), (decodePositions 5 0x7a2f0ae8c1485c24d380be2), ((Nat.shiftLeft 1 13595)), ((Nat.shiftLeft 1 1715) ||| (Nat.shiftLeft 1 2215) ||| (Nat.shiftLeft 1 33383)), ((Nat.shiftLeft 1 7359) ||| (Nat.shiftLeft 1 22883)), 0, ((Nat.shiftLeft 1 14538) ||| (Nat.shiftLeft 1 21626)), ((Nat.shiftLeft 1 8795) ||| (Nat.shiftLeft 1 22883) ||| (Nat.shiftLeft 1 37996)), 0, ((Nat.shiftLeft 1 19555) ||| (Nat.shiftLeft 1 23546) ||| (Nat.shiftLeft 1 37996)), 0, (decodePositions 7 0x2202c3751061cb0934e0cc9c170b00ef7), (decodePositions 4 0x128d6176682ca505503), ((Nat.shiftLeft 1 17793)), 0, ((Nat.shiftLeft 1 2535)), (decodePositions 7 0x251b035d306b320b7f41658c27dd805db), ((Nat.shiftLeft 1 9886) ||| (Nat.shiftLeft 1 32777) ||| (Nat.shiftLeft 1 33452)), 0, ((Nat.shiftLeft 1 22883)), 0, 0], [⟨(some 0), 5570, 6, false, 1182⟩, ⟨(some 1), 11972, 12, false, 6797⟩, ⟨(some 3), 5410, 5, false, 985⟩, ⟨(some 6), 23374, 12, true, 6082⟩, ⟨(some 8), 39812, 13, false, 7628⟩, ⟨(some 9), 9094, 3, false, 6446⟩], 0x200000d8580200000501903000828002032040000180320000d21101000⟩,
    0⟩,
  ⟨⟨5491, 0, []⟩,
    ⟨5491, rawLanesWithFallback 5491 0 #v[((Nat.shiftLeft 1 17982)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17982)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 17982)), 0, 0, 0, 0], [⟨(some 1), 11973, 12, false, 6923⟩], 0x80000000000000000000000010000000000000000000000000004⟩,
    0⟩,
  ⟨⟨5508, 0, []⟩,
    ⟨5508, rawLanesWithFallback 5508 0 #v[((Nat.shiftLeft 1 37990)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 37990)), 0, 0, 0, 0], [⟨(some 2), 5421, 1, true, 2301⟩], 0x100000000000000000000000000000000000000000000000000008⟩,
    0⟩,
  ⟨⟨5516, 0, []⟩,
    ⟨5516, rawLanesWithFallback 5516 0 #v[0, 0, ((Nat.shiftLeft 1 23311) ||| (Nat.shiftLeft 1 23672)), ((Nat.shiftLeft 1 27625)), 0, (decodePositions 4 0xf9de1b4fc3246843de), 0, ((Nat.shiftLeft 1 21468)), 0, 0, 0, ((Nat.shiftLeft 1 12415) ||| (Nat.shiftLeft 1 20343)), ((Nat.shiftLeft 1 2745)), ((Nat.shiftLeft 1 22898) ||| (Nat.shiftLeft 1 31404)), 0, ((Nat.shiftLeft 1 20343)), 0, 0, 0, ((Nat.shiftLeft 1 30057) ||| (Nat.shiftLeft 1 30682) ||| (Nat.shiftLeft 1 37643)), 0, 0, 0, ((Nat.shiftLeft 1 27583))], [⟨(some 0), 5544, 9, false, 2905⟩, ⟨(some 1), 11985, 4, false, 6875⟩, ⟨(some 2), 5410, 5, false, 985⟩, ⟨(some 4), 5490, 0, false, 5490⟩, ⟨(some 5), 2517, 0, true, 1241⟩, ⟨(some 8), 39825, 3, true, 6183⟩, ⟨(some 9), 9117, 15, false, 7649⟩], 0x8000000008080000000000400101002014000000008000001100000810800000⟩,
    0⟩
]

private theorem apcqiReplayRows9_25_checked : apcqiReplayRows9_25.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_25_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_25 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_25_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
