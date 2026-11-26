module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_12 : List RawMixedReplayRow := [
  ⟨⟨871, 0, []⟩, ⟨871, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 27426)), 0, ((Nat.shiftLeft 1 39448))], [⟨(some 8), 1109, 0, false, 1109⟩], 0x400001000000000000000000000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨874, 0, []⟩, ⟨874, #v[0, ((Nat.shiftLeft 1 11208) ||| (Nat.shiftLeft 1 39181)), ((Nat.shiftLeft 1 6575) ||| (Nat.shiftLeft 1 39181)), 0, ((Nat.shiftLeft 1 6575) ||| (Nat.shiftLeft 1 11208)), 0, 0, 0, ((Nat.shiftLeft 1 11513)), 0, ((Nat.shiftLeft 1 11047)), 0, 0, ((Nat.shiftLeft 1 11047)), ((Nat.shiftLeft 1 11047)), ((Nat.shiftLeft 1 6823)), ((Nat.shiftLeft 1 33008)), 0, ((Nat.shiftLeft 1 11208) ||| (Nat.shiftLeft 1 39181)), 0, 0, ((Nat.shiftLeft 1 39181)), 0, ((Nat.shiftLeft 1 1839) ||| (Nat.shiftLeft 1 39181))], [⟨(some 0), 950, 0, false, 950⟩, ⟨(some 2), 3631, 7, false, 2996⟩, ⟨(some 7), 5884, 5, false, 1449⟩, ⟨(some 8), 1104, 9, true, 386⟩, ⟨(some 9), 32530, 13, true, 5333⟩], 0x200000040000004000000800440080000000020002000000000050000102004000⟩, 0⟩,
  ⟨⟨878, 0, []⟩, ⟨878, #v[(decodePositions 4 0x8b8c0eee01ba80004d), (decodePositions 12 0x104da1c3c837630676d0ab3015158167682a7204c5e07c880ed681caf), (decodePositions 13 0x9a7211b90217944136881e90d16c115901c1682e1805ba80a9c80f91005e8), ((Nat.shiftLeft 1 31106) ||| (Nat.shiftLeft 1 38266)), ((Nat.shiftLeft 1 1512)), ((Nat.shiftLeft 1 8473) ||| (Nat.shiftLeft 1 29329)), ((Nat.shiftLeft 1 28358)), (decodePositions 7 0x218283cc104dee08b8c01ab402678004d), ((Nat.shiftLeft 1 31106)), 0, 0, 0, ((Nat.shiftLeft 1 20246)), 0, (decodePositions 11 0x1f3183e20079820ba74137b822e303fef0605c099a4131a0130d), (decodePositions 17 0x9a7212eb023720387906b6a0d16c19db42e4d8495407f6c0c7cc170c0262f03e440597c0aba805e8), ((Nat.shiftLeft 1 1282) ||| (Nat.shiftLeft 1 31380) ||| (Nat.shiftLeft 1 34799)), (decodePositions 11 0x269c842f28826d103d219db42a2b0495407f880b3b4153901ba6), ((Nat.shiftLeft 1 24983)), (decodePositions 6 0x4d518860a07fde0ff70125081acc), ((Nat.shiftLeft 1 3705) ||| (Nat.shiftLeft 1 35130)), ((Nat.shiftLeft 1 17828)), ((Nat.shiftLeft 1 12870)), 0], [⟨(some 0), 946, 0, false, 946⟩, ⟨(some 1), 15278, 9, false, 1138⟩, ⟨(some 3), 4829, 0, true, 3507⟩, ⟨(some 6), 26054, 6, false, 1987⟩, ⟨(some 8), 1120, 0, false, 1120⟩, ⟨(some 9), 32534, 9, false, 1303⟩], 0x2020000280c01303600c0d8080000400000000400c0c00a08010c0181b03402⟩, 0⟩,
  ⟨⟨879, 0, []⟩, ⟨879, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26319)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1381) ||| (Nat.shiftLeft 1 26319))], [⟨(some 2), 3645, 7, false, 2219⟩, ⟨(some 4), 2086, 14, true, 1091⟩, ⟨(some 6), 26055, 1, true, 5795⟩], 0x50000000000000000000000000000000000000400000000000000000000000000⟩, 0⟩,
  ⟨⟨880, 0, []⟩, ⟨880, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 39428)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33503)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 15280, 11, false, 1144⟩, ⟨(some 3), 4827, 10, false, 3766⟩], 0x8000000000000000001000000000000⟩, 0⟩,
  ⟨⟨883, 0, []⟩, ⟨883, #v[(decodePositions 9 0x8a040f9de196943210063f309fda107a80fb000c73), (decodePositions 24 0x11558218083df787bd90df00157642a5c852dc0a3f6142e425138397d06cea0ce7018e382f5305e1c0bbf4174702e2e04d66085f40b5a00ca5), (decodePositions 9 0x7d450be86179282b4e052dc0644c0b8ec156001e9e), ((Nat.shiftLeft 1 3614) ||| (Nat.shiftLeft 1 4181) ||| (Nat.shiftLeft 1 5750)), (decodePositions 7 0x1792828fd83e7e05580084a0097e01211), 0, (decodePositions 22 0x45560872f0f7de1be0033a0064f70c566152e428fd83675067380c71c178702efd05d1c085f40f4f01da302d6804e8c065400ca5), ((Nat.shiftLeft 1 761) ||| (Nat.shiftLeft 1 22667) ||| (Nat.shiftLeft 1 25536)), ((Nat.shiftLeft 1 4812) ||| (Nat.shiftLeft 1 11321)), (decodePositions 14 0x3ea2865250c0e817d0c2b4e04a27067380c71c178702efd057a40aa840f4f00d30), (decodePositions 4 0x587a055a0082a81033), ((Nat.shiftLeft 1 7587) ||| (Nat.shiftLeft 1 31727)), (decodePositions 5 0x64f10a3f611d98156001211), ((Nat.shiftLeft 1 26393) ||| (Nat.shiftLeft 1 36892)), (decodePositions 8 0x1229e1f3381df801fcc020aa03878012080227), (decodePositions 20 0x122f022ab04397886020f71c1e710366b866030ca2c18fe4296e02f0e05dfa0a55813598211303b460702009d1805bd), (decodePositions 9 0x8a040fcfc1bfe4251d02f7f05ee4098640eb781568), (decodePositions 12 0x13a9c1ee3836bb065250ca2c15a701cbe836750638e084a009d180c4c), (decodePositions 10 0x4e65093c00f7de181d02b4e03c8c062880bc38177e80b7d), (decodePositions 6 0x32d2855d00a71c13fb417bf81055), ((Nat.shiftLeft 1 25297)), (decodePositions 16 0xf7de1ee3837c0065250ad38157642a5c852dc08b4c1086815ec0285d042fa077d80b5a005ed), 0, (decodePositions 11 0x1f5143df7865250be8615a701a8202f0e05dfa0aa84109400d30)], [⟨(some 0), 939, 10, true, 299⟩, ⟨(some 1), 15283, 12, true, 299⟩, ⟨(some 3), 4837, 10, false, 883⟩, ⟨(some 6), 26059, 1, true, 5854⟩, ⟨(some 8), 1111, 0, false, 1111⟩, ⟨(some 9), 32539, 3, false, 1111⟩], 0xd040030300480d81303406d0901840406c0001b432104098180060600da1b03206⟩, 0⟩,
  ⟨⟨884, 0, []⟩, ⟨884, #v[0, ((Nat.shiftLeft 1 31373)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 3629, 0, false, 3629⟩], 0x4000⟩, 0⟩,
  ⟨⟨898, 0, []⟩, ⟨898, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9180)), 0, 0, ((Nat.shiftLeft 1 9180)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9180)), 0, ((Nat.shiftLeft 1 9180)), 0], [⟨(some 4), 2097, 0, false, 2097⟩, ⟨(some 5), 21004, 5, false, 1930⟩], 0x100000400000000000000000000000000100000000400000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows11_12_checked : mhnbReplayRows11_12.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_12_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_12 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_12_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
