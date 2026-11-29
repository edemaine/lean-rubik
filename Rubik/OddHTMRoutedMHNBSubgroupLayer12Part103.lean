module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_103 : List RawMixedReplayRow := [
  ⟨⟨6212, 0, []⟩, ⟨6212, #v[0, ((Nat.shiftLeft 1 8346)), ((Nat.shiftLeft 1 23922) ||| (Nat.shiftLeft 1 37519)), 0, 0, ((Nat.shiftLeft 1 25184)), ((Nat.shiftLeft 1 14089) ||| (Nat.shiftLeft 1 19359)), 0, 0, ((Nat.shiftLeft 1 21330)), 0, (decodePositions 4 0xa6a40dfd41b84812f8), ((Nat.shiftLeft 1 23922)), 0, 0, ((Nat.shiftLeft 1 13760) ||| (Nat.shiftLeft 1 25014)), ((Nat.shiftLeft 1 16444)), ((Nat.shiftLeft 1 19359) ||| (Nat.shiftLeft 1 23988) ||| (Nat.shiftLeft 1 37680)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 32168))], [⟨(some 2), 9114, 0, false, 9114⟩, ⟨(some 4), 6905, 13, true, 6761⟩, ⟨(some 5), 813, 0, true, 785⟩, ⟨(some 7), 26253, 11, false, 17949⟩], 0x100000000000000010008280000000200c0000200000001002000000008020000⟩, 0⟩,
  ⟨⟨6213, 0, []⟩, ⟨6213, #v[0, ((Nat.shiftLeft 1 30291)), ((Nat.shiftLeft 1 3996) ||| (Nat.shiftLeft 1 22926)), ((Nat.shiftLeft 1 22619)), ((Nat.shiftLeft 1 13611)), 0, ((Nat.shiftLeft 1 13611) ||| (Nat.shiftLeft 1 13618)), ((Nat.shiftLeft 1 22619)), ((Nat.shiftLeft 1 16805) ||| (Nat.shiftLeft 1 22619)), ((Nat.shiftLeft 1 22926) ||| (Nat.shiftLeft 1 33218)), 0, ((Nat.shiftLeft 1 37681)), 0, ((Nat.shiftLeft 1 22619)), ((Nat.shiftLeft 1 22619) ||| (Nat.shiftLeft 1 36610)), ((Nat.shiftLeft 1 3996)), 0, ((Nat.shiftLeft 1 13611)), ((Nat.shiftLeft 1 400)), 0, ((Nat.shiftLeft 1 1824)), 0, 0, ((Nat.shiftLeft 1 2770) ||| (Nat.shiftLeft 1 12377) ||| (Nat.shiftLeft 1 13507))], [⟨(some 0), 6289, 4, false, 3452⟩, ⟨(some 1), 10531, 11, false, 2067⟩, ⟨(some 2), 9115, 15, false, 9029⟩, ⟨(some 7), 26252, 14, false, 16172⟩, ⟨(some 8), 36204, 3, true, 1885⟩, ⟨(some 9), 7607, 11, true, 6119⟩], 0x404000002000010000100000502004000008003005000100080000201080802000⟩, 0⟩,
  ⟨⟨6214, 0, []⟩, ⟨6214, #v[0, ((Nat.shiftLeft 1 79) ||| (Nat.shiftLeft 1 7456) ||| (Nat.shiftLeft 1 25322)), (decodePositions 6 0x40858340f03a4004220054a0004f), 0, ((Nat.shiftLeft 1 4232) ||| (Nat.shiftLeft 1 22994) ||| (Nat.shiftLeft 1 26507)), ((Nat.shiftLeft 1 36611) ||| (Nat.shiftLeft 1 39749)), (decodePositions 4 0xcf160d3d408440004f), 0, ((Nat.shiftLeft 1 36611)), ((Nat.shiftLeft 1 2708)), 0, 0, (decodePositions 7 0x2042c360e054fb033d204220031b8004f), 0, 0, (decodePositions 6 0x391186c1c0c5d40d37c0e0081088), 0, (decodePositions 5 0x678b098f80d37c084400f43), ((Nat.shiftLeft 1 26507)), 0, ((Nat.shiftLeft 1 36611) ||| (Nat.shiftLeft 1 39749)), (decodePositions 5 0x34df03a4007004054a00237), 0, 0], [⟨(some 0), 6293, 8, false, 2073⟩, ⟨(some 1), 10535, 11, false, 2073⟩, ⟨(some 8), 36206, 1, true, 6389⟩, ⟨(some 9), 7603, 5, true, 6389⟩], 0x20320400000903000c0c00000606000000012000018090260200181a02000⟩, 0⟩,
  ⟨⟨6215, 0, []⟩, ⟨6215, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 28489)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 683) ||| (Nat.shiftLeft 1 8068)), 0], [⟨(some 0), 6292, 4, true, 907⟩, ⟨(some 1), 10534, 11, false, 2072⟩, ⟨(some 9), 7602, 5, true, 1349⟩], 0x1008000000000000000000000002000000000000000000080000000000000000⟩, 0⟩,
  ⟨⟨6223, 0, []⟩, ⟨6223, #v[((Nat.shiftLeft 1 15975)), 0, (decodePositions 4 0xe1441ab08232182b8b), 0, 0, 0, ((Nat.shiftLeft 1 17265) ||| (Nat.shiftLeft 1 28834)), 0, 0, 0, 0, 0, 0, (decodePositions 6 0x3fdf076a00e40e15e3421220204e), ((Nat.shiftLeft 1 25881)), ((Nat.shiftLeft 1 28834)), 0, 0, 0, 0, (decodePositions 4 0xe006081380c8a810b9), ((Nat.shiftLeft 1 24974)), ((Nat.shiftLeft 1 23752) ||| (Nat.shiftLeft 1 30368)), ((Nat.shiftLeft 1 28834))], [⟨(some 0), 6280, 0, false, 6280⟩, ⟨(some 1), 10559, 11, false, 1953⟩, ⟨(some 2), 9014, 15, false, 479⟩, ⟨(some 4), 6927, 0, false, 6927⟩, ⟨(some 6), 21223, 4, true, 7015⟩, ⟨(some 7), 26257, 9, false, 7874⟩, ⟨(some 9), 7669, 0, false, 7669⟩], 0x40410105020000000000001040087000000000000000000a0000000002a000008⟩, 0⟩,
  ⟨⟨6225, 0, []⟩, ⟨6225, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 17695)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9017, 15, true, 1953⟩], 0x800000000000⟩, 0⟩,
  ⟨⟨6227, 0, []⟩, ⟨6227, #v[0, ((Nat.shiftLeft 1 5990)), ((Nat.shiftLeft 1 10816) ||| (Nat.shiftLeft 1 12182)), 0, 0, 0, ((Nat.shiftLeft 1 6778)), 0, 0, 0, ((Nat.shiftLeft 1 11430)), ((Nat.shiftLeft 1 16231) ||| (Nat.shiftLeft 1 37786)), ((Nat.shiftLeft 1 16231) ||| (Nat.shiftLeft 1 21017)), 0, 0, ((Nat.shiftLeft 1 1020)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12536) ||| (Nat.shiftLeft 1 16231) ||| (Nat.shiftLeft 1 32547)), 0, ((Nat.shiftLeft 1 16231))], [⟨(some 2), 9012, 15, false, 389⟩, ⟨(some 4), 6928, 0, false, 6928⟩, ⟨(some 7), 26261, 6, true, 6452⟩, ⟨(some 8), 36139, 3, true, 1861⟩], 0x10000800000000000000040000000108050020000000008000000000002004000⟩, 0⟩,
  ⟨⟨6231, 0, []⟩, ⟨6231, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4043) ||| (Nat.shiftLeft 1 7520)), 0, 0], [⟨(some 1), 10550, 11, false, 1954⟩, ⟨(some 7), 26269, 15, false, 6094⟩], 0x820000000000000000000000000000000000000000000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_103_checked : mhnbReplayRows12_103.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_103_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_103 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_103_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
