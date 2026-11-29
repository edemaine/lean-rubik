module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_74 : List RawMixedReplayRow := [
  ⟨⟨2381, 0, []⟩, ⟨2381, #v[((Nat.shiftLeft 1 17721)), ((Nat.shiftLeft 1 2157)), 0, 0, 0, ((Nat.shiftLeft 1 13220)), ((Nat.shiftLeft 1 25355)), ((Nat.shiftLeft 1 16613) ||| (Nat.shiftLeft 1 21324)), 0, ((Nat.shiftLeft 1 38458)), 0, ((Nat.shiftLeft 1 38458) ||| (Nat.shiftLeft 1 39361)), ((Nat.shiftLeft 1 38458) ||| (Nat.shiftLeft 1 39361)), ((Nat.shiftLeft 1 21324)), ((Nat.shiftLeft 1 28060)), 0, 0, 0, ((Nat.shiftLeft 1 38458)), 0, ((Nat.shiftLeft 1 29416)), 0, 0, 0], [⟨(some 0), 4486, 5, false, 2074⟩, ⟨(some 1), 17519, 9, false, 6305⟩, ⟨(some 5), 23261, 4, false, 5519⟩, ⟨(some 8), 2563, 0, true, 1885⟩, ⟨(some 9), 31199, 8, true, 6119⟩], 0x2000008000000000100020200400001000000888010000000000001002⟩, 0⟩,
  ⟨⟨2382, 0, []⟩, ⟨2382, #v[((Nat.shiftLeft 1 2436)), 0, 0, 0, ((Nat.shiftLeft 1 34820)), 0, 0, 0, ((Nat.shiftLeft 1 14803) ||| (Nat.shiftLeft 1 27910)), ((Nat.shiftLeft 1 8502) ||| (Nat.shiftLeft 1 34820)), 0, ((Nat.shiftLeft 1 19839)), 0, (decodePositions 4 0xda0c1b3241ce982613), 0, 0, 0, ((Nat.shiftLeft 1 8502) ||| (Nat.shiftLeft 1 34820)), 0, ((Nat.shiftLeft 1 8143)), 0, 0, ((Nat.shiftLeft 1 2759) ||| (Nat.shiftLeft 1 34227)), 0], [⟨(some 0), 4481, 10, false, 1991⟩, ⟨(some 1), 17506, 14, false, 1991⟩, ⟨(some 9), 31186, 1, true, 6301⟩], 0x1000000000080000100000000202000008000010040000000000200000000002⟩, 0⟩,
  ⟨⟨2384, 0, []⟩, ⟨2384, #v[0, 0, ((Nat.shiftLeft 1 23424)), 0, 0, 0, 0, ((Nat.shiftLeft 1 11754) ||| (Nat.shiftLeft 1 25827)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 38790)), 0, 0, ((Nat.shiftLeft 1 204)), ((Nat.shiftLeft 1 6128) ||| (Nat.shiftLeft 1 13046)), 0, 0, 0], [⟨(some 0), 4477, 12, false, 1357⟩, ⟨(some 1), 17505, 8, false, 6309⟩, ⟨(some 8), 2547, 0, true, 2069⟩, ⟨(some 9), 31185, 1, true, 6201⟩], 0x4040040000000200000000000000000000004080000000000100000000⟩, 0⟩,
  ⟨⟨2386, 0, []⟩, ⟨2386, #v[((Nat.shiftLeft 1 12293) ||| (Nat.shiftLeft 1 22614)), 0, 0, (decodePositions 4 0xc72016158266883005), 0, 0, 0, 0, ((Nat.shiftLeft 1 12293) ||| (Nat.shiftLeft 1 22614)), 0, ((Nat.shiftLeft 1 22614)), 0, 0, 0, ((Nat.shiftLeft 1 22614)), 0, ((Nat.shiftLeft 1 12293)), ((Nat.shiftLeft 1 9939)), 0, ((Nat.shiftLeft 1 19665)), 0, 0, ((Nat.shiftLeft 1 12293)), 0], [⟨(some 4), 2841, 10, true, 2375⟩, ⟨(some 5), 23266, 5, true, 3479⟩, ⟨(some 6), 25426, 5, false, 1232⟩, ⟨(some 9), 31182, 8, false, 5331⟩], 0x80000001000020002000010000000000080000600000000000014000000020⟩, 0⟩,
  ⟨⟨2387, 0, []⟩, ⟨2387, #v[((Nat.shiftLeft 1 22508)), ((Nat.shiftLeft 1 6419)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20035) ||| (Nat.shiftLeft 1 28881)), ((Nat.shiftLeft 1 21889)), 0, ((Nat.shiftLeft 1 24270)), 0, ((Nat.shiftLeft 1 35049)), 0, 0, 0, ((Nat.shiftLeft 1 18875)), ((Nat.shiftLeft 1 25555)), ((Nat.shiftLeft 1 2459)), 0, 0, ((Nat.shiftLeft 1 28122)), ((Nat.shiftLeft 1 11576))], [⟨(some 0), 4479, 10, false, 1965⟩, ⟨(some 2), 2168, 13, true, 43⟩, ⟨(some 3), 2723, 0, false, 2723⟩, ⟨(some 4), 2840, 0, false, 2840⟩, ⟨(some 5), 23267, 4, true, 6273⟩, ⟨(some 7), 5261, 8, true, 943⟩], 0x80400000000100808000000000001000020000080280000000000000000008002⟩, 0⟩,
  ⟨⟨2521, 0, []⟩, ⟨2521, #v[((Nat.shiftLeft 1 28667)), 0, ((Nat.shiftLeft 1 22894)), ((Nat.shiftLeft 1 13653)), 0, ((Nat.shiftLeft 1 13653) ||| (Nat.shiftLeft 1 28667)), 0, ((Nat.shiftLeft 1 11280) ||| (Nat.shiftLeft 1 28667)), ((Nat.shiftLeft 1 28667)), ((Nat.shiftLeft 1 4897)), ((Nat.shiftLeft 1 28667)), 0, ((Nat.shiftLeft 1 32019)), ((Nat.shiftLeft 1 28667)), ((Nat.shiftLeft 1 570) ||| (Nat.shiftLeft 1 28667)), 0, 0, ((Nat.shiftLeft 1 4897)), ((Nat.shiftLeft 1 30594)), ((Nat.shiftLeft 1 28667)), ((Nat.shiftLeft 1 9840) ||| (Nat.shiftLeft 1 28667)), ((Nat.shiftLeft 1 8206)), 0, ((Nat.shiftLeft 1 27277))], [⟨(some 2), 2570, 9, true, 1158⟩, ⟨(some 3), 2597, 10, true, 2355⟩, ⟨(some 4), 2620, 10, false, 2523⟩, ⟨(some 6), 25561, 11, true, 1465⟩, ⟨(some 7), 5287, 15, false, 3402⟩], 0x10000801802004000400000006004008000020041002400000400001002000008⟩, 0⟩,
  ⟨⟨2523, 0, []⟩, ⟨2523, #v[0, ((Nat.shiftLeft 1 18967)), ((Nat.shiftLeft 1 38280)), 0, ((Nat.shiftLeft 1 314)), 0, 0, 0, 0, ((Nat.shiftLeft 1 33119)), 0, ((Nat.shiftLeft 1 39999)), 0, ((Nat.shiftLeft 1 15226)), ((Nat.shiftLeft 1 39997)), 0, 0, ((Nat.shiftLeft 1 314) ||| (Nat.shiftLeft 1 3040) ||| (Nat.shiftLeft 1 23003)), ((Nat.shiftLeft 1 314) ||| (Nat.shiftLeft 1 8887) ||| (Nat.shiftLeft 1 13959)), 0, ((Nat.shiftLeft 1 23053)), ((Nat.shiftLeft 1 28049)), ((Nat.shiftLeft 1 23053)), ((Nat.shiftLeft 1 10546))], [⟨(some 0), 4819, 12, false, 1339⟩, ⟨(some 1), 17649, 9, true, 6212⟩, ⟨(some 3), 2594, 6, true, 1158⟩, ⟨(some 6), 25563, 8, false, 924⟩, ⟨(some 8), 2349, 0, false, 2349⟩, ⟨(some 9), 31329, 1, true, 1401⟩], 0x100200080800000180900000004008000400000080000000000000200100200000⟩, 0⟩,
  ⟨⟨2539, 0, []⟩, ⟨2539, #v[((Nat.shiftLeft 1 18168)), 0, 0, ((Nat.shiftLeft 1 18168) ||| (Nat.shiftLeft 1 23395) ||| (Nat.shiftLeft 1 27851)), 0, ((Nat.shiftLeft 1 4854) ||| (Nat.shiftLeft 1 23395)), 0, 0, ((Nat.shiftLeft 1 4854) ||| (Nat.shiftLeft 1 18168) ||| (Nat.shiftLeft 1 27851)), 0, ((Nat.shiftLeft 1 18168)), 0, 0, (decodePositions 4 0x8df00496006a680bdf), 0, 0, ((Nat.shiftLeft 1 18168)), 0, 0, ((Nat.shiftLeft 1 27851)), ((Nat.shiftLeft 1 18168)), 0, ((Nat.shiftLeft 1 6244) ||| (Nat.shiftLeft 1 18168)), 0], [⟨(some 0), 4803, 4, true, 158⟩, ⟨(some 2), 2576, 9, true, 1166⟩, ⟨(some 4), 2632, 10, false, 1827⟩, ⟨(some 5), 23419, 1, false, 1306⟩, ⟨(some 7), 5303, 15, false, 3406⟩], 0xa0000200800000004000000091000000080000480000008400005000000020⟩, 0⟩
]

private theorem mhnbReplayRows12_74_checked : mhnbReplayRows12_74.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_74_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_74 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_74_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
