module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer10
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows11_39 : List RawMixedReplayRow := [
  ⟨⟨3446, 0, []⟩, ⟨3446, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 25347)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 2903, 13, true, 33⟩], 0x80000000000000000000000000000⟩, 0⟩,
  ⟨⟨3452, 0, []⟩, ⟨3452, #v[0, 0, 0, ((Nat.shiftLeft 1 39529)), 0, 0, 0, 0, ((Nat.shiftLeft 1 4070)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 39529)), 0, 0, ((Nat.shiftLeft 1 5383)), 0], [⟨(some 2), 3569, 0, false, 3569⟩, ⟨(some 4), 2897, 13, true, 41⟩, ⟨(some 5), 20733, 2, false, 1281⟩], 0x100000000400000000000000000000000000000080000000000004000000000⟩, 0⟩,
  ⟨⟨3507, 0, []⟩, ⟨3507, #v[((Nat.shiftLeft 1 12969) ||| (Nat.shiftLeft 1 13191)), ((Nat.shiftLeft 1 11971) ||| (Nat.shiftLeft 1 16406) ||| (Nat.shiftLeft 1 39197)), ((Nat.shiftLeft 1 29458) ||| (Nat.shiftLeft 1 39576)), (decodePositions 6 0x493a87b340e99c18c7c2e9281038), (decodePositions 11 0x264744c688775c0d7c2174a42c97853da0a6f214db0255983176), ((Nat.shiftLeft 1 13191) ||| (Nat.shiftLeft 1 31540)), (decodePositions 4 0x1323a1d818176182090), 0, ((Nat.shiftLeft 1 12969) ||| (Nat.shiftLeft 1 31540)), ((Nat.shiftLeft 1 6263) ||| (Nat.shiftLeft 1 31231)), ((Nat.shiftLeft 1 4189) ||| (Nat.shiftLeft 1 10985) ||| (Nat.shiftLeft 1 18758)), (decodePositions 5 0x98d10e7a21cc4829ed01f26), 0, (decodePositions 6 0x3d9a04297084ea0ce1c086581038), ((Nat.shiftLeft 1 13191) ||| (Nat.shiftLeft 1 37191) ||| (Nat.shiftLeft 1 37194)), ((Nat.shiftLeft 1 9011) ||| (Nat.shiftLeft 1 39121)), ((Nat.shiftLeft 1 14773)), 0, ((Nat.shiftLeft 1 19054) ||| (Nat.shiftLeft 1 32077) ||| (Nat.shiftLeft 1 39576)), (decodePositions 6 0x4a16892750f8dc1a3041d6b822f2), ((Nat.shiftLeft 1 8905)), ((Nat.shiftLeft 1 11971)), (decodePositions 10 0x4a1689275122942451c3e16874ce0928c109d419c3817cd), (decodePositions 8 0x1323a2634442b787cdc0d7c214f6829bc84ab3)], [⟨(some 0), 3955, 10, true, 883⟩, ⟨(some 1), 18626, 10, true, 9294⟩, ⟨(some 2), 3028, 14, true, 1093⟩, ⟨(some 4), 3405, 0, false, 3405⟩, ⟨(some 5), 20817, 2, true, 1167⟩, ⟨(some 7), 7827, 11, true, 6229⟩, ⟨(some 8), 1592, 9, true, 878⟩, ⟨(some 9), 33837, 12, true, 6401⟩], 0x4dd99002200c889000000404888232000088111020400008182036ec4808302020⟩, 0⟩,
  ⟨⟨3569, 0, []⟩, ⟨3569, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3615)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 33806, 2, false, 8254⟩], 0x1000000000000000000000000000000⟩, 0⟩,
  ⟨⟨3596, 0, []⟩, ⟨3596, #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 29116)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 7916, 0, false, 7916⟩], 0x400000000000000000000000000000⟩, 0⟩,
  ⟨⟨3624, 0, []⟩, ⟨3624, #v[((Nat.shiftLeft 1 11609)), ((Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 25156)), 0, (decodePositions 12 0x134302145442158716b0dc7210c0013d681e3a0293a04f0809808007a), ((Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 32305) ||| (Nat.shiftLeft 1 38473)), (decodePositions 6 0x371c843000293a04f0809808007a), ((Nat.shiftLeft 1 25014) ||| (Nat.shiftLeft 1 25156)), ((Nat.shiftLeft 1 16848) ||| (Nat.shiftLeft 1 17152)), (decodePositions 6 0x428a870ad0293a04f0809808007a), 0, (decodePositions 4 0xd6520e80005ba8007a), (decodePositions 4 0xc36c16ea41f2402192), ((Nat.shiftLeft 1 32305) ||| (Nat.shiftLeft 1 38473)), ((Nat.shiftLeft 1 11609)), (decodePositions 7 0x23ae028708149d0278404ec809808007a), ((Nat.shiftLeft 1 15944) ||| (Nat.shiftLeft 1 25014)), ((Nat.shiftLeft 1 16848) ||| (Nat.shiftLeft 1 17152)), 0, (decodePositions 6 0x41f487e310ee221891030db02f21), (decodePositions 4 0xdc9a0e80005ba8008a), ((Nat.shiftLeft 1 9917) ||| (Nat.shiftLeft 1 17152) ||| (Nat.shiftLeft 1 39448)), 0, ((Nat.shiftLeft 1 122) ||| (Nat.shiftLeft 1 10157) ||| (Nat.shiftLeft 1 17152)), 0], [⟨(some 1), 19224, 3, false, 2996⟩, ⟨(some 2), 4837, 10, false, 883⟩, ⟨(some 3), 2076, 0, false, 2076⟩, ⟨(some 4), 883, 0, false, 883⟩, ⟨(some 5), 23816, 6, false, 883⟩, ⟨(some 7), 8726, 9, false, 883⟩, ⟨(some 8), 3631, 7, false, 2996⟩, ⟨(some 9), 34104, 6, false, 2996⟩], 0x140000282705b00002884198004040890180006080a04130c048e7000082008⟩, 0⟩,
  ⟨⟨3666, 0, []⟩, ⟨3666, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18743)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 4857, 10, false, 3767⟩], 0x100000000000000000000⟩, 0⟩,
  ⟨⟨3766, 0, []⟩, ⟨3766, #v[0, 0, ((Nat.shiftLeft 1 2164)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18260)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2164)), 0, 0], [⟨(some 4), 1359, 0, false, 1359⟩, ⟨(some 6), 29013, 13, false, 7121⟩, ⟨(some 7), 8852, 13, false, 5924⟩], 0x100000000000000000020000000000000000000000000000000040000000⟩, 0⟩
]

private theorem mhnbReplayRows11_39_checked : mhnbReplayRows11_39.all (fun row => row.checkFast mhnbPhaseLayer10) = true := by
  decide +kernel

theorem mhnbReplayRows11_39_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows11_39 c).Sound 11 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer10_sound mhnbReplayRows11_39_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
