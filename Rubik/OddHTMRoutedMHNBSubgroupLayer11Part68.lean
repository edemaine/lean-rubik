module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_68 : List RawMixedReplayRow := [
  ⟨⟨9294, 0, []⟩, ⟨9294, #v[(decodePositions 9 0x9d62116fc2258840a987beb0f7cc1d78432e900c1d), (decodePositions 10 0x4cd3088d0104ca1ff60321c8525808cf210f4c1a3e00ddd), ((Nat.shiftLeft 1 17431) ||| (Nat.shiftLeft 1 22404)), (decodePositions 4 0x1062414c0027f403140), (decodePositions 4 0xdcfc11140123701cea), ((Nat.shiftLeft 1 20456)), (decodePositions 9 0x9a0012d261ff603dcb873b60c6e013fa4233c81fa5), 0, ((Nat.shiftLeft 1 14302)), (decodePositions 4 0xe8ee18320233c81f80), (decodePositions 9 0x9c01111841efac3df3064c30c7fc0c6f409998126e), ((Nat.shiftLeft 1 21261) ||| (Nat.shiftLeft 1 25998)), (decodePositions 6 0x31b8054ba09656119e40fc001cea), ((Nat.shiftLeft 1 32196)), ((Nat.shiftLeft 1 12608) ||| (Nat.shiftLeft 1 22392) ||| (Nat.shiftLeft 1 39937)), (decodePositions 4 0x111a01fbb43e1601bbf), (decodePositions 5 0x64c30c7fc07a6c09998126e), (decodePositions 14 0x4b4d07fd80fdbc190e4303705be60a4b0119e41ae88347c0602207e000b2500ddd), (decodePositions 7 0x223403064060630882e0592809ff80710), (decodePositions 7 0x1ef983261863fe0414c05a1809998126e), ((Nat.shiftLeft 1 39025)), (decodePositions 12 0xffb01eba03cf7864390c0dc16f98292c0467908ba0110d80b2500ddd), ((Nat.shiftLeft 1 7976)), ((Nat.shiftLeft 1 40275))], [⟨(some 0), 8249, 2, false, 7169⟩, ⟨(some 1), 14351, 4, false, 7169⟩, ⟨(some 6), 24386, 10, false, 9294⟩, ⟨(some 8), 39367, 1, false, 1111⟩, ⟨(some 9), 5698, 5, false, 1111⟩], 0x40130300440da0b03406c000184060690001b030040018180220400d00303406⟩, 0⟩,
  ⟨⟨9306, 0, []⟩, ⟨9306, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24645)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23096)), 0], [⟨(some 0), 8234, 6, true, 956⟩, ⟨(some 1), 14345, 10, false, 12929⟩], 0x8000000000000000400000000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨9535, 0, []⟩, ⟨9535, #v[(decodePositions 4 0xfd0c1d2d0392e0695c), ((Nat.shiftLeft 1 575) ||| (Nat.shiftLeft 1 15352) ||| (Nat.shiftLeft 1 19263)), (decodePositions 4 0x10e8c1fe84259f81ac8), (decodePositions 8 0xe9681a57030be056240873c0fd74102280710), ((Nat.shiftLeft 1 11538) ||| (Nat.shiftLeft 1 30541)), (decodePositions 10 0x409f07b130f3881e0502d9b0418407f040bd7816c082045), (decodePositions 5 0x552b09bae12cfc18478023f), (decodePositions 4 0x12c6e24aac390682d66), (decodePositions 11 0x23f44414f879c40f02810d7820c202f5e05b020b11c086080651), ((Nat.shiftLeft 1 15352) ||| (Nat.shiftLeft 1 19263) ||| (Nat.shiftLeft 1 27245)), (decodePositions 13 0x813e101f21e0503b7b8441e086bc106101f0b02f5e05b020b084102281eb0), 0, (decodePositions 5 0x97820ee9a0b448083180e1d), (decodePositions 6 0x392e0695c09df012ab81fae80710), (decodePositions 5 0x725c0c2f80fd74086081075), (decodePositions 10 0x4bc1087460f3b21a9b426eb848d1077f00ca7c168902aa8), (decodePositions 4 0x11a221c9701fae82045), ((Nat.shiftLeft 1 3613) ||| (Nat.shiftLeft 1 11538) ||| (Nat.shiftLeft 1 33137)), (decodePositions 7 0x1fe843cec86a6d0967e0efe00d6401063), (decodePositions 19 0x204f8407c87ed50f6261e7103c0a069790b66c106101fc103ebb05f5a0bd78179902d810408a072d408608048f), (decodePositions 4 0x12c6e1c97034ae04aae), (decodePositions 4 0x10812205c41689009ed), (decodePositions 6 0x3efd8725c0d2b80fd74086081075), ((Nat.shiftLeft 1 575) ||| (Nat.shiftLeft 1 19263) ||| (Nat.shiftLeft 1 19927))], [⟨(some 0), 7408, 0, false, 7408⟩, ⟨(some 1), 14471, 3, false, 7408⟩, ⟨(some 2), 6542, 6, false, 1291⟩, ⟨(some 3), 6310, 0, false, 6310⟩, ⟨(some 4), 9294, 0, false, 9294⟩, ⟨(some 5), 4555, 10, false, 1291⟩, ⟨(some 7), 29665, 9, false, 9294⟩, ⟨(some 8), 35647, 2, false, 2996⟩, ⟨(some 9), 9528, 4, false, 2996⟩], 0x4905e18a048e4d49980028c5c5a0bc248000cba0625e0f1499a72402d003026058⟩, 0⟩,
  ⟨⟨9631, 0, []⟩, ⟨9631, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15785)), 0, 0, ((Nat.shiftLeft 1 15785)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 15785)), 0, 0, ((Nat.shiftLeft 1 15785)), 0], [⟨(some 3), 6104, 6, false, 5349⟩, ⟨(some 6), 25181, 4, false, 5349⟩], 0x40000000200000000000000008000000200000000000000000000000000000⟩, 0⟩,
  ⟨⟨9681, 0, []⟩, ⟨9681, #v[0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4748) ||| (Nat.shiftLeft 1 18575)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3586)), 0, 0, 0, ((Nat.shiftLeft 1 3586) ||| (Nat.shiftLeft 1 27100)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3586)), ((Nat.shiftLeft 1 35265)), 0, 0, 0], [⟨(some 2), 6823, 0, false, 6823⟩, ⟨(some 4), 8914, 8, false, 6823⟩, ⟨(some 8), 35605, 2, true, 405⟩, ⟨(some 9), 9466, 7, true, 309⟩], 0x204000000000000002000000000800000000000021000000000000000⟩, 0⟩,
  ⟨⟨11564, 0, []⟩, ⟨11564, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29854)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 11900, 11, false, 11564⟩], 0x400000000000000000000000000⟩, 0⟩,
  ⟨⟨11589, 0, []⟩, ⟨11589, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 12845) ||| (Nat.shiftLeft 1 13056)), 0, ((Nat.shiftLeft 1 10390)), 0, 0, 0, ((Nat.shiftLeft 1 12845)), 0, ((Nat.shiftLeft 1 10390) ||| (Nat.shiftLeft 1 12845))], [⟨(some 0), 11593, 8, false, 184⟩, ⟨(some 9), 22150, 7, false, 5229⟩], 0x4000010000000000100080400000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨11661, 0, []⟩, ⟨11661, #v[((Nat.shiftLeft 1 39802)), 0, 0, ((Nat.shiftLeft 1 39802)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 39472, 5, false, 11828⟩, ⟨(some 9), 21814, 4, true, 7912⟩], 0x2000000400⟩, 0⟩
]

private theorem mhnbReplayRows11_68_checked : mhnbReplayRows11_68.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_68_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_68 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_68_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
