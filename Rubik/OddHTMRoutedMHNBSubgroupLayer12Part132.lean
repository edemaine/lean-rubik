module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_132 : List RawMixedReplayRow := [
  ⟨⟨9268, 0, []⟩, ⟨9268, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14381)), ((Nat.shiftLeft 1 16661)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14381)), 0, 0, 0, 0, ((Nat.shiftLeft 1 14381))], [⟨(some 4), 6286, 0, false, 6286⟩, ⟨(some 8), 39393, 8, false, 8999⟩], 0x40000000000000800000000000000000000000000004000800000000000000000⟩, 0⟩,
  ⟨⟨9270, 0, []⟩, ⟨9270, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 26311)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2154)), 0, 0], [⟨(some 8), 39385, 3, true, 4006⟩, ⟨(some 9), 5746, 5, false, 895⟩], 0x1000000000000000000000000000800000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9294, 0, []⟩, ⟨9294, #v[((Nat.shiftLeft 1 10867)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9820)), ((Nat.shiftLeft 1 31123)), 0, ((Nat.shiftLeft 1 9820)), ((Nat.shiftLeft 1 35928)), 0, 0, 0, ((Nat.shiftLeft 1 40061)), ((Nat.shiftLeft 1 9820)), ((Nat.shiftLeft 1 8153) ||| (Nat.shiftLeft 1 31219)), 0, 0, 0], [⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 1), 14351, 4, false, 7169⟩, ⟨(some 9), 5698, 5, false, 1111⟩], 0x20040100000000100001000008008000000000000000000000000400⟩, 0⟩,
  ⟨⟨9306, 0, []⟩, ⟨9306, #v[0, ((Nat.shiftLeft 1 21541)), 0, 0, 0, 0, ((Nat.shiftLeft 1 7155)), 0, 0, 0, ((Nat.shiftLeft 1 22308)), ((Nat.shiftLeft 1 21541)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 7155)), ((Nat.shiftLeft 1 7155)), 0, 0, 0, 0, 0], [⟨(some 4), 6298, 7, false, 6286⟩, ⟨(some 5), 4293, 10, false, 1437⟩, ⟨(some 7), 29446, 4, false, 17731⟩], 0x802000000000000000080400000000000800000000000010000⟩, 0⟩,
  ⟨⟨9535, 0, []⟩, ⟨9535, #v[(decodePositions 21 0x947811a52204b8409288120101f21fb543e0c87b130f38817f942ce1056380a4661061016c082c99039da05e800b6380715), (decodePositions 21 0x8841101ca1ef543d0c8774d0e42219efc3119853af085c2104bc203f82d7b04fc2077a80cad818290302401cd8034b00357), (decodePositions 7 0x221043dea86a6d0825e0f784191380353), (decodePositions 10 0x407c87f720fe9c1ec4c3ce205fe5083080f85816c0816c7), (decodePositions 13 0x883510cd21c84438ed867bf0a75e101fc1ef082a410302401ca002d400357), (decodePositions 16 0x1322c22234409708125102401f0642ff285ca507c2c0ee3c13c28272e00f1001c5402e2805a6), (decodePositions 20 0x134d821f3c3ba6872110e3b61c29433df853af0825e101fc1f0002f6e05af60a90413f08182900d2c016d802d4002ff), (decodePositions 4 0xd2b812ab810228152b), (decodePositions 14 0x4c8b0888d1025c20494409007a3e0b94a148cc1dc78176500f1001c5402e2805a6), (decodePositions 25 0x87cf10f7421024407287bd50ee9a1bd7434be867bf0cbdc14ebc26698407f07e6c0f78416bd828fb04fc209ea40cad818290302401c24034b00357), (decodePositions 11 0x251903e0c868910836e0ee3c1c910278500f1001c5402e2805a6), (decodePositions 9 0x88410e4221a9b4334205fd80be8812cfc1689027e1), (decodePositions 14 0x441a887cf10cd21c84438ed867bf0a75e146c0203f83de10548201cd802d400357), (decodePositions 15 0x203e43fb907f4e0f8e41ec4c3ce205fe50a2a61184820db8418407c2c0b6041022816c7), (decodePositions 14 0x43e0080f90fee41ec4c3d5f879c40bfca1107820db8418407c2c0c14417af02d81), (decodePositions 11 0x24db046868813c0f7aa1c84438528697d09caa104bc1ef080652), (decodePositions 23 0x21884407c87f720fdaa1ec4c3d1f079c40d2f217f9420db84184081b20f8581c9102d8104f0a07cc40eea81cb500f100171402d3005a1), (decodePositions 16 0x12a12220d44334881470e3b619efc29d7851b00825e101fc1ef082a41037fe0604802d400357), (decodePositions 6 0x442087bd5099a6104bc1ef081746), (decodePositions 11 0x17f94291983e160771e09e1413970078800e2a0171402d3005a1), (decodePositions 25 0x94d81025c204944090080f90fdaa1f1c83e0c87b130f3881e164335f85fe50b3841519429198418407c2c0b604164c8204502f4004b3407b100715), (decodePositions 15 0x23434441a886690e3b619efc29d7851b00825e101fc1ef082a4100e50016a001ab802ff), (decodePositions 14 0x43e0080f90fdaa1ec4c3ce2066bf0bfca1107820c203e1605ebc0b6041022816c7), (decodePositions 24 0x126d8221044334884090ee9a1c76c38d206f5d0cf7e172b02b7c84cd3080fe0f7841dcc82d7b0548209f8413d48182900e1201a5802d4002ff)], [⟨(some 0), 7408, 0, false, 7408⟩, ⟨(some 1), 14471, 3, false, 7408⟩, ⟨(some 2), 6542, 6, false, 1291⟩, ⟨(some 3), 6310, 0, false, 6310⟩, ⟨(some 4), 9294, 0, false, 9294⟩, ⟨(some 5), 4555, 10, false, 1291⟩, ⟨(some 6), 24629, 9, false, 6310⟩, ⟨(some 7), 29665, 9, false, 9294⟩, ⟨(some 8), 35647, 2, false, 2996⟩, ⟨(some 9), 9528, 4, false, 2996⟩], 0x2f89789524e44d1a09526e4544e92f068858cb9b665e0705ab2304807d338b532e⟩, 0⟩,
  ⟨⟨9631, 0, []⟩, ⟨9631, #v[0, 0, 0, ((Nat.shiftLeft 1 23858)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23858)), 0], [⟨(some 6), 25181, 4, false, 5349⟩], 0x200000000000000000000000000000000000000000000000000010000000000⟩, 0⟩,
  ⟨⟨9649, 0, []⟩, ⟨9649, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39954)), 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 35521, 2, true, 44⟩], 0x80000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9661, 0, []⟩, ⟨9661, #v[0, (decodePositions 4 0xff341c5bc2a2f81e54), ((Nat.shiftLeft 1 2815)), ((Nat.shiftLeft 1 18507)), ((Nat.shiftLeft 1 2815)), ((Nat.shiftLeft 1 12226) ||| (Nat.shiftLeft 1 38927)), ((Nat.shiftLeft 1 2815) ||| (Nat.shiftLeft 1 27798) ||| (Nat.shiftLeft 1 39506)), 0, 0, 0, ((Nat.shiftLeft 1 3847) ||| (Nat.shiftLeft 1 37063)), ((Nat.shiftLeft 1 6323) ||| (Nat.shiftLeft 1 21599) ||| (Nat.shiftLeft 1 23727)), ((Nat.shiftLeft 1 7908) ||| (Nat.shiftLeft 1 23727) ||| (Nat.shiftLeft 1 28214)), ((Nat.shiftLeft 1 6094) ||| (Nat.shiftLeft 1 16168)), 0, 0, ((Nat.shiftLeft 1 6094) ||| (Nat.shiftLeft 1 39752)), 0, ((Nat.shiftLeft 1 7764)), ((Nat.shiftLeft 1 504) ||| (Nat.shiftLeft 1 2928)), 0, 0, 0, ((Nat.shiftLeft 1 21599))], [⟨(some 0), 7880, 0, false, 7880⟩, ⟨(some 1), 14702, 10, false, 11732⟩, ⟨(some 8), 35533, 2, true, 45⟩, ⟨(some 9), 9426, 7, true, 188⟩], 0x800000000c00800002020000010020200c018000000000180100480001103000⟩, 0⟩
]

private theorem mhnbReplayRows12_132_checked : mhnbReplayRows12_132.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_132_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_132 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_132_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
