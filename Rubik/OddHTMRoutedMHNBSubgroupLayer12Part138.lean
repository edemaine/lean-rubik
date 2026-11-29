module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_138 : List RawMixedReplayRow := [
  ⟨⟨13949, 0, []⟩, ⟨13949, #v[0, 0, ((Nat.shiftLeft 1 3842) ||| (Nat.shiftLeft 1 26416)), 0, ((Nat.shiftLeft 1 26163)), 0, ((Nat.shiftLeft 1 26163)), 0, 0, ((Nat.shiftLeft 1 26163)), 0, ((Nat.shiftLeft 1 3842) ||| (Nat.shiftLeft 1 26416)), ((Nat.shiftLeft 1 26908)), 0, 0, ((Nat.shiftLeft 1 3842) ||| (Nat.shiftLeft 1 26416)), 0, ((Nat.shiftLeft 1 26163)), ((Nat.shiftLeft 1 3842)), 0, 0, 0, 0, ((Nat.shiftLeft 1 3842) ||| (Nat.shiftLeft 1 7683))], [⟨(some 1), 8897, 15, true, 1977⟩, ⟨(some 8), 13952, 6, true, 2729⟩], 0x408000000000000100200040800000004408000020000000100000400081000000⟩, 0⟩,
  ⟨⟨13966, 0, []⟩, ⟨13966, #v[0, (decodePositions 4 0xe33218908301100f81), ((Nat.shiftLeft 1 3969) ||| (Nat.shiftLeft 1 7025) ||| (Nat.shiftLeft 1 28998)), (decodePositions 8 0x125aa242a0369985fcf05dcc09e5c128281b39), ((Nat.shiftLeft 1 18490) ||| (Nat.shiftLeft 1 19914) ||| (Nat.shiftLeft 1 24610)), (decodePositions 4 0x105a2184a02fe783c00), (decodePositions 6 0x38cc865b30c48418088191780f81), (decodePositions 7 0x26c64496a890a8105a21ada42fe7821da), (decodePositions 8 0x125aa20b44391286d330d2aa11d601cc602ee6), (decodePositions 5 0x859f0e33218908191780f81), (decodePositions 5 0x90a80cb7c17f3c261b81b39), ((Nat.shiftLeft 1 3969) ||| (Nat.shiftLeft 1 7025) ||| (Nat.shiftLeft 1 28998)), (decodePositions 5 0x75150ea221b8782c008483a), (decodePositions 7 0x24b544854082d10cdfc17f3c1e0002ee6), ((Nat.shiftLeft 1 26046) ||| (Nat.shiftLeft 1 37032)), ((Nat.shiftLeft 1 3969) ||| (Nat.shiftLeft 1 28998)), (decodePositions 6 0x496a88b6a0d92617f3c1e0002ee6), ((Nat.shiftLeft 1 5486) ||| (Nat.shiftLeft 1 22529) ||| (Nat.shiftLeft 1 23927)), (decodePositions 5 0x95090e28c0ae180db880f81), (decodePositions 4 0x1244822da82fe783c00), 0, (decodePositions 5 0x654209074055b807c0801bb), (decodePositions 13 0x92d512150224ec4168882bd0e44a1ada423ac03c0005dcc0941410ed01b39), (decodePositions 5 0x62420645e055b8091600f81)], [⟨(some 0), 13661, 4, false, 1895⟩, ⟨(some 1), 8901, 15, false, 1895⟩, ⟨(some 2), 34887, 9, false, 14087⟩, ⟨(some 3), 37059, 12, true, 14132⟩, ⟨(some 4), 16096, 3, false, 11564⟩, ⟨(some 5), 14087, 0, false, 14087⟩, ⟨(some 6), 14227, 4, true, 14132⟩, ⟨(some 7), 13772, 13, false, 11564⟩], 0x1281a04b0000502480a0e8024500940141244a04a068250050b408025024808000⟩, 0⟩,
  ⟨⟨13967, 0, []⟩, ⟨13967, #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4706)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13660, 14, true, 1497⟩], 0x80000000000000000⟩, 0⟩,
  ⟨⟨13978, 0, []⟩, ⟨13978, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2040) ||| (Nat.shiftLeft 1 31811)), 0, 0, ((Nat.shiftLeft 1 211) ||| (Nat.shiftLeft 1 25869) ||| (Nat.shiftLeft 1 31957)), 0, 0, 0, 0, ((Nat.shiftLeft 1 24909)), (decodePositions 4 0xf9aa1ec14338902da6), 0, 0, 0, 0], [⟨(some 0), 13646, 2, false, 8560⟩, ⟨(some 1), 8944, 6, false, 5793⟩, ⟨(some 9), 22379, 7, true, 3449⟩], 0x80c0080000000000202000001000000000000000000000000000000⟩, 0⟩,
  ⟨⟨13986, 0, []⟩, ⟨13986, #v[((Nat.shiftLeft 1 13175)), (decodePositions 7 0x25fe4420186a460adf61407c0994808f6), ((Nat.shiftLeft 1 22267)), ((Nat.shiftLeft 1 13175)), ((Nat.shiftLeft 1 40301)), ((Nat.shiftLeft 1 10275) ||| (Nat.shiftLeft 1 35966)), (decodePositions 6 0x420187f720ce2a175082b7d80bc5), ((Nat.shiftLeft 1 13175) ||| (Nat.shiftLeft 1 35966)), ((Nat.shiftLeft 1 13175)), ((Nat.shiftLeft 1 3615) ||| (Nat.shiftLeft 1 4905)), ((Nat.shiftLeft 1 3610) ||| (Nat.shiftLeft 1 35966)), ((Nat.shiftLeft 1 4788)), (decodePositions 6 0x4eb687f720d48c19110280f80bc5), ((Nat.shiftLeft 1 35966) ||| (Nat.shiftLeft 1 37769)), ((Nat.shiftLeft 1 3610)), (decodePositions 4 0x13ada2100c05e2808f6), ((Nat.shiftLeft 1 13175)), (decodePositions 5 0x56fb026520430804fe008f6), (decodePositions 5 0x92bc0fee4191103173056fb), ((Nat.shiftLeft 1 13175)), ((Nat.shiftLeft 1 13175)), (decodePositions 5 0x8a7e1080619c5405e2808f6), ((Nat.shiftLeft 1 2295) ||| (Nat.shiftLeft 1 3610) ||| (Nat.shiftLeft 1 13175)), (decodePositions 5 0x92bc0e4d204ca405e2808f6)], [⟨(some 0), 13634, 4, false, 1894⟩, ⟨(some 1), 8949, 14, false, 6105⟩, ⟨(some 2), 34855, 2, false, 19244⟩, ⟨(some 7), 13727, 0, false, 13727⟩, ⟨(some 8), 13933, 1, true, 2074⟩, ⟨(some 9), 22387, 7, true, 3452⟩], 0x80900b0300200582a81002c09000022060090120100200dc080300400402382002⟩, 0⟩,
  ⟨⟨13987, 0, []⟩, ⟨13987, #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16638)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33267)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 5), 14133, 14, false, 14009⟩, ⟨(some 8), 13932, 6, false, 45⟩], 0x100000000000000400000000000000000000000⟩, 0⟩,
  ⟨⟨14009, 0, []⟩, ⟨14009, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14563)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11914) ||| (Nat.shiftLeft 1 28921)), ((Nat.shiftLeft 1 5060)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 13614, 14, true, 1947⟩, ⟨(some 3), 36974, 2, false, 13709⟩], 0x1000400000000000000010000000000000000000000000⟩, 0⟩,
  ⟨⟨14012, 0, []⟩, ⟨14012, #v[0, 0, ((Nat.shiftLeft 1 35339)), 0, 0, 0, ((Nat.shiftLeft 1 27019)), ((Nat.shiftLeft 1 35400)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24132)), 0, ((Nat.shiftLeft 1 35339)), 0, 0, 0, 0, 0], [⟨(some 8), 14029, 12, true, 2373⟩, ⟨(some 9), 22367, 13, false, 2015⟩], 0x10000040000000000000000000000004008000000000100000000⟩, 0⟩
]

private theorem mhnbReplayRows12_138_checked : mhnbReplayRows12_138.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_138_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_138 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_138_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
