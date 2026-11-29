module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_104 : List RawMixedReplayRow := [
  ⟨⟨6232, 0, []⟩, ⟨6232, #v[0, 0, ((Nat.shiftLeft 1 8100)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 26273, 15, false, 6045⟩], 0x40000000⟩, 0⟩,
  ⟨⟨6233, 0, []⟩, ⟨6233, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 5540) ||| (Nat.shiftLeft 1 21944)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6270, 6, true, 1306⟩, ⟨(some 1), 10549, 11, false, 1949⟩], 0x6000000000000000000000000000000000⟩, 0⟩,
  ⟨⟨6235, 0, []⟩, ⟨6235, #v[0, ((Nat.shiftLeft 1 30348)), ((Nat.shiftLeft 1 36546)), 0, 0, 0, ((Nat.shiftLeft 1 34487) ||| (Nat.shiftLeft 1 36303)), 0, 0, ((Nat.shiftLeft 1 34487)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18099) ||| (Nat.shiftLeft 1 29020)), 0, ((Nat.shiftLeft 1 35777)), ((Nat.shiftLeft 1 36303) ||| (Nat.shiftLeft 1 39039)), 0, 0, 0, 0, 0], [⟨(some 3), 9784, 15, true, 6280⟩, ⟨(some 6), 21235, 3, true, 3449⟩, ⟨(some 8), 36131, 1, true, 5847⟩, ⟨(some 9), 7676, 0, false, 7676⟩], 0x2020000090000000000000000080000002000000000080200000⟩, 0⟩,
  ⟨⟨6236, 0, []⟩, ⟨6236, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 25423)), 0, ((Nat.shiftLeft 1 8696)), 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 4209)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 16148)), 0], [⟨(some 1), 10545, 11, false, 1967⟩, ⟨(some 7), 26277, 15, false, 8951⟩, ⟨(some 8), 36129, 1, true, 5817⟩, ⟨(some 9), 7678, 5, false, 2607⟩], 0x400000000000000000040000000000000000000000010000000400000000000⟩, 0⟩,
  ⟨⟨6237, 0, []⟩, ⟨6237, #v[((Nat.shiftLeft 1 30562)), ((Nat.shiftLeft 1 24525) ||| (Nat.shiftLeft 1 38180)), ((Nat.shiftLeft 1 9238)), ((Nat.shiftLeft 1 15688)), 0, 0, 0, ((Nat.shiftLeft 1 15688) ||| (Nat.shiftLeft 1 20605)), 0, 0, 0, ((Nat.shiftLeft 1 9238) ||| (Nat.shiftLeft 1 19306)), ((Nat.shiftLeft 1 1380) ||| (Nat.shiftLeft 1 17287) ||| (Nat.shiftLeft 1 24525)), 0, ((Nat.shiftLeft 1 34911)), (decodePositions 4 0x12a4824774120b0198c), ((Nat.shiftLeft 1 19362)), 0, ((Nat.shiftLeft 1 6540)), ((Nat.shiftLeft 1 9333)), 0, ((Nat.shiftLeft 1 32000) ||| (Nat.shiftLeft 1 39122)), ((Nat.shiftLeft 1 24107) ||| (Nat.shiftLeft 1 39323)), 0], [⟨(some 0), 6265, 12, true, 3387⟩, ⟨(some 1), 10544, 11, false, 1966⟩, ⟨(some 2), 9011, 15, true, 1965⟩, ⟨(some 3), 9780, 1, false, 8908⟩, ⟨(some 6), 21237, 15, false, 6783⟩, ⟨(some 7), 26276, 15, false, 6068⟩, ⟨(some 9), 7679, 0, false, 7679⟩], 0x101082000100200000101200100000c02400000000104000000000200400c002⟩, 0⟩,
  ⟨⟨6267, 0, []⟩, ⟨6267, #v[0, ((Nat.shiftLeft 1 10760)), 0, 0, ((Nat.shiftLeft 1 39433)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30127)), 0, 0, ((Nat.shiftLeft 1 23829)), ((Nat.shiftLeft 1 6060)), 0, ((Nat.shiftLeft 1 31182))], [⟨(some 2), 9285, 11, true, 7865⟩, ⟨(some 3), 9520, 7, true, 7107⟩, ⟨(some 8), 36514, 8, false, 7676⟩, ⟨(some 9), 7467, 9, true, 5847⟩], 0x20001000080000020000000000000000000000000000000000020000000100000⟩, 0⟩,
  ⟨⟨6269, 0, []⟩, ⟨6269, #v[0, 0, 0, ((Nat.shiftLeft 1 23652)), 0, 0, 0, ((Nat.shiftLeft 1 23652)), 0, 0, 0, ((Nat.shiftLeft 1 29624)), ((Nat.shiftLeft 1 29624)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 23652)), 0], [⟨(some 8), 36512, 7, false, 7675⟩], 0x800000000000000000000000000200400000000004000000000040000000000⟩, 0⟩,
  ⟨⟨6271, 0, []⟩, ⟨6271, #v[((Nat.shiftLeft 1 15168) ||| (Nat.shiftLeft 1 23204)), ((Nat.shiftLeft 1 2798) ||| (Nat.shiftLeft 1 25931)), 0, 0, ((Nat.shiftLeft 1 12130) ||| (Nat.shiftLeft 1 36990)), 0, ((Nat.shiftLeft 1 26546)), 0, 0, ((Nat.shiftLeft 1 8736) ||| (Nat.shiftLeft 1 11770)), 0, 0, 0, 0, ((Nat.shiftLeft 1 5687)), (decodePositions 4 0x116100bd880577002be), ((Nat.shiftLeft 1 22104)), ((Nat.shiftLeft 1 11770) ||| (Nat.shiftLeft 1 36990)), 0, ((Nat.shiftLeft 1 5293) ||| (Nat.shiftLeft 1 5687) ||| (Nat.shiftLeft 1 26421)), 0, 0, ((Nat.shiftLeft 1 5293) ||| (Nat.shiftLeft 1 10620) ||| (Nat.shiftLeft 1 37176)), ((Nat.shiftLeft 1 11770))], [⟨(some 0), 6232, 0, false, 6232⟩, ⟨(some 1), 10593, 11, false, 1919⟩, ⟨(some 8), 36504, 12, true, 3985⟩, ⟨(some 9), 7471, 5, false, 5223⟩], 0x40081800000c0000101400c0d00000000000001020000000080020000000300006⟩, 0⟩
]

private theorem mhnbReplayRows12_104_checked : mhnbReplayRows12_104.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_104_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_104 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_104_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
