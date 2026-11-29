module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_66 : List RawMixedReplayRow := [
  ⟨⟨2052, 0, []⟩, ⟨2052, #v[0, 0, 0, ((Nat.shiftLeft 1 19129)), 0, ((Nat.shiftLeft 1 23875) ||| (Nat.shiftLeft 1 24134)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18804)), 0, ((Nat.shiftLeft 1 38767)), ((Nat.shiftLeft 1 38767)), ((Nat.shiftLeft 1 18804)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1670)), 0], [⟨(some 0), 1689, 10, true, 1384⟩, ⟨(some 1), 17268, 12, true, 1384⟩, ⟨(some 9), 32293, 3, true, 1384⟩], 0x8000000000000000000900200000008000000000000000300000400000000⟩, 0⟩,
  ⟨⟨2066, 0, []⟩, ⟨2066, #v[0, ((Nat.shiftLeft 1 15352)), ((Nat.shiftLeft 1 26763)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8241)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8241)), 0, 0], [⟨(some 0), 1794, 10, true, 1339⟩, ⟨(some 1), 17204, 11, false, 6212⟩], 0x10000000000000000000000000004000000000000000000000001001000⟩, 0⟩,
  ⟨⟨2067, 0, []⟩, ⟨2067, #v[((Nat.shiftLeft 1 23139)), ((Nat.shiftLeft 1 117) ||| (Nat.shiftLeft 1 26759)), 0, ((Nat.shiftLeft 1 12714) ||| (Nat.shiftLeft 1 14346) ||| (Nat.shiftLeft 1 17148)), 0, ((Nat.shiftLeft 1 19163)), ((Nat.shiftLeft 1 19627)), 0, ((Nat.shiftLeft 1 23139) ||| (Nat.shiftLeft 1 34562)), 0, ((Nat.shiftLeft 1 12714) ||| (Nat.shiftLeft 1 34562)), 0, ((Nat.shiftLeft 1 12709) ||| (Nat.shiftLeft 1 14309)), 0, ((Nat.shiftLeft 1 10347) ||| (Nat.shiftLeft 1 30838) ||| (Nat.shiftLeft 1 34562)), ((Nat.shiftLeft 1 10897) ||| (Nat.shiftLeft 1 18310) ||| (Nat.shiftLeft 1 20278)), ((Nat.shiftLeft 1 34562)), ((Nat.shiftLeft 1 10897) ||| (Nat.shiftLeft 1 20278)), ((Nat.shiftLeft 1 20278)), (decodePositions 5 0x99e310e04169c02d31831aa), (decodePositions 5 0x6a130d4141994c26cc8338f), ((Nat.shiftLeft 1 12211)), 0, 0], [⟨(some 0), 1795, 10, true, 955⟩, ⟨(some 1), 17205, 11, false, 6213⟩, ⟨(some 2), 868, 0, false, 868⟩, ⟨(some 3), 3639, 0, true, 2219⟩, ⟨(some 5), 22251, 10, true, 5229⟩, ⟨(some 7), 7089, 11, true, 5865⟩, ⟨(some 8), 3284, 0, true, 1316⟩, ⟨(some 9), 32397, 13, true, 7173⟩], 0x802060b80200400429081800204000110000440004020000040800004008⟩, 0⟩,
  ⟨⟨2068, 0, []⟩, ⟨2068, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 22566)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1448) ||| (Nat.shiftLeft 1 5710) ||| (Nat.shiftLeft 1 38010)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24687))], [⟨(some 4), 4846, 10, false, 2301⟩, ⟨(some 6), 27244, 4, false, 2248⟩, ⟨(some 8), 3282, 0, true, 1194⟩], 0x40000000000000000000010000000000000000000004000000000000000000000⟩, 0⟩,
  ⟨⟨2069, 0, []⟩, ⟨2069, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 11124) ||| (Nat.shiftLeft 1 30694)), 0, ((Nat.shiftLeft 1 2352) ||| (Nat.shiftLeft 1 21279)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 1798, 10, true, 1091⟩, ⟨(some 1), 17207, 11, false, 6201⟩, ⟨(some 3), 3641, 10, false, 2219⟩, ⟨(some 9), 32399, 8, true, 6087⟩], 0x1200101000000000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨2071, 0, []⟩, ⟨2071, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34012)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 34012)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17195, 11, false, 6207⟩], 0x400000000000000010000000000000000000000000000⟩, 0⟩,
  ⟨⟨2072, 0, []⟩, ⟨2072, #v[0, ((Nat.shiftLeft 1 3335)), 0, ((Nat.shiftLeft 1 6783)), ((Nat.shiftLeft 1 7519)), ((Nat.shiftLeft 1 32174)), 0, ((Nat.shiftLeft 1 5153)), 0, 0, ((Nat.shiftLeft 1 32174)), 0, ((Nat.shiftLeft 1 3335) ||| (Nat.shiftLeft 1 38925)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4336) ||| (Nat.shiftLeft 1 5153)), 0], [⟨(some 0), 1789, 10, true, 1435⟩, ⟨(some 1), 17193, 11, false, 6215⟩, ⟨(some 4), 4833, 10, false, 3047⟩], 0x8000000000000000000000000020000010000000040000200400400010000⟩, 0⟩,
  ⟨⟨2073, 0, []⟩, ⟨2073, #v[((Nat.shiftLeft 1 2998)), ((Nat.shiftLeft 1 5677)), ((Nat.shiftLeft 1 25116) ||| (Nat.shiftLeft 1 28186) ||| (Nat.shiftLeft 1 40314)), ((Nat.shiftLeft 1 14469) ||| (Nat.shiftLeft 1 20096)), (decodePositions 4 0x133220fb5412628162d), 0, ((Nat.shiftLeft 1 25116)), ((Nat.shiftLeft 1 11051)), 0, ((Nat.shiftLeft 1 6471) ||| (Nat.shiftLeft 1 40314)), ((Nat.shiftLeft 1 2998) ||| (Nat.shiftLeft 1 10235) ||| (Nat.shiftLeft 1 27915)), ((Nat.shiftLeft 1 5677)), ((Nat.shiftLeft 1 15069)), 0, ((Nat.shiftLeft 1 10235)), ((Nat.shiftLeft 1 7683) ||| (Nat.shiftLeft 1 10335)), ((Nat.shiftLeft 1 2998)), 0, ((Nat.shiftLeft 1 5677) ||| (Nat.shiftLeft 1 10335)), ((Nat.shiftLeft 1 20096) ||| (Nat.shiftLeft 1 26942)), 0, ((Nat.shiftLeft 1 5677)), ((Nat.shiftLeft 1 5018)), ((Nat.shiftLeft 1 5677))], [⟨(some 0), 1788, 10, true, 859⟩, ⟨(some 1), 17192, 8, false, 6214⟩, ⟨(some 3), 3631, 7, false, 2996⟩, ⟨(some 4), 4832, 10, false, 3092⟩, ⟨(some 6), 27249, 4, false, 7408⟩, ⟨(some 8), 3266, 0, true, 1226⟩, ⟨(some 9), 32384, 3, true, 7147⟩], 0x10000840000c012000020080801000400101019400001000400043080084840400⟩, 0⟩
]

private theorem mhnbReplayRows12_66_checked : mhnbReplayRows12_66.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_66_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_66 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_66_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
