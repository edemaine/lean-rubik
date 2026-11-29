module

public import Rubik.OddHTMRoutedMHNBSubgroupLayer11
public import Rubik.OddHTMRoutedPhaseFastReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def mhnbReplayRows12_102 : List RawMixedReplayRow := [
  ⟨⟨6189, 0, []⟩, ⟨6189, #v[0, ((Nat.shiftLeft 1 17232) ||| (Nat.shiftLeft 1 35102)), 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 13522)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 20540) ||| (Nat.shiftLeft 1 21743)), ((Nat.shiftLeft 1 17232)), ((Nat.shiftLeft 1 32887)), 0, 0, 0, 0], [⟨(some 0), 6313, 8, false, 225⟩, ⟨(some 1), 10461, 11, false, 1485⟩, ⟨(some 2), 9088, 11, true, 6208⟩, ⟨(some 8), 36237, 13, false, 6185⟩], 0x100110200000000000000004000000000000000000000000002000⟩, 0⟩,
  ⟨⟨6199, 0, []⟩, ⟨6199, #v[0, ((Nat.shiftLeft 1 35467)), (decodePositions 4 0x1325e22a2c1fb900493), 0, ((Nat.shiftLeft 1 5524) ||| (Nat.shiftLeft 1 32229)), 0, ((Nat.shiftLeft 1 39606)), 0, 0, ((Nat.shiftLeft 1 16242)), 0, 0, ((Nat.shiftLeft 1 14249)), 0, 0, (decodePositions 6 0x30e9837a9066c40c3bc16bf818f4), 0, ((Nat.shiftLeft 1 13154) ||| (Nat.shiftLeft 1 38363)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 18735) ||| (Nat.shiftLeft 1 32434) ||| (Nat.shiftLeft 1 35467))], [⟨(some 2), 9111, 15, false, 7679⟩, ⟨(some 4), 6894, 5, true, 155⟩, ⟨(some 5), 793, 3, true, 210⟩, ⟨(some 7), 26233, 6, false, 7850⟩], 0x250000000000000000400025000000100000000800000001000002000048010000⟩, 0⟩,
  ⟨⟨6201, 0, []⟩, ⟨6201, #v[0, 0, 0, 0, ((Nat.shiftLeft 1 22409)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 6300, 6, false, 783⟩], 0x200000000000⟩, 0⟩,
  ⟨⟨6205, 0, []⟩, ⟨6205, #v[(decodePositions 6 0x451287d9b0c872105b80a4080f57), (decodePositions 10 0x4912892210d3aa0e084187b02ef3051ca0605c07b400f06), (decodePositions 7 0x248944910891f10d3aa0e084177980f06), (decodePositions 7 0x258e846c108d0607c8c09aa80402802a8), (decodePositions 4 0xf542146c022c882ef3), (decodePositions 6 0x46c108d060f566179801f23035a6), (decodePositions 6 0x4ddf069d50c5720bbcc078300766), (decodePositions 11 0x25e884b1d094f61297a2495846c1089d60f5661e8d4114501942), (decodePositions 8 0x1243c214783d5987a3508916065080bd8002a8), ((Nat.shiftLeft 1 17809)), (decodePositions 8 0x11a0c1eacc2f3003e4606b4c05ec00534805ce), (decodePositions 9 0x69d50a360141f4248b836ee02f5603c1806e9009ed), ((Nat.shiftLeft 1 29473) ||| (Nat.shiftLeft 1 31393)), (decodePositions 4 0x1243c1e4b021770228a), (decodePositions 13 0x92560f5661e8d4321c85e60089160d69818ac027ad045140278004b4002a8), (decodePositions 8 0x1244a2488434ea862b90bc90146c014d980f06), (decodePositions 6 0x3c96059c50b2a609aa80bc8005ce), (decodePositions 10 0x4912892210f0c61a754315c851b00a0fa05eac07b400f06), (decodePositions 8 0xd3aa18ae41d0482ef3051ca0605c078300766), (decodePositions 8 0x12e6624878321c8416e06520065080bd800968), (decodePositions 8 0x12c74253d8466f8851e100a81eacc3d1a8474b), (decodePositions 12 0x123e21f67434ea85e480b01c146c0248b838210536603c1806e9009ed), (decodePositions 10 0x4b1d08d0610a3c1bd2c1f23026aa02f60021c402e7002a8), ((Nat.shiftLeft 1 15883) ||| (Nat.shiftLeft 1 23176))], [⟨(some 0), 6296, 6, false, 1383⟩, ⟨(some 1), 10521, 2, false, 1383⟩, ⟨(some 2), 9105, 6, true, 7677⟩, ⟨(some 3), 9737, 15, true, 1235⟩, ⟨(some 4), 6906, 5, true, 755⟩, ⟨(some 6), 21205, 12, true, 1235⟩, ⟨(some 7), 26247, 2, true, 7677⟩, ⟨(some 8), 36202, 1, true, 6205⟩, ⟨(some 9), 7587, 9, true, 6205⟩], 0x981b13006c0c01b0360680d89803018c0d09804206c0c01913182c0c01803606⟩, 0⟩,
  ⟨⟨6207, 0, []⟩, ⟨6207, #v[((Nat.shiftLeft 1 35564)), 0, 0, ((Nat.shiftLeft 1 6996)), 0, 0, 0, ((Nat.shiftLeft 1 35564)), ((Nat.shiftLeft 1 6359) ||| (Nat.shiftLeft 1 6996)), 0, ((Nat.shiftLeft 1 6996) ||| (Nat.shiftLeft 1 30359)), 0, 0, 0, ((Nat.shiftLeft 1 6996)), 0, ((Nat.shiftLeft 1 6996)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 9103, 6, true, 7676⟩, ⟨(some 4), 6910, 5, true, 875⟩, ⟨(some 5), 805, 0, true, 763⟩, ⟨(some 7), 26245, 9, true, 7856⟩], 0x8000020000000000a0000480800000000020000000020⟩, 0⟩,
  ⟨⟨6208, 0, []⟩, ⟨6208, #v[((Nat.shiftLeft 1 24322)), ((Nat.shiftLeft 1 4345) ||| (Nat.shiftLeft 1 21460)), ((Nat.shiftLeft 1 21460)), 0, (decodePositions 5 0x7dff0d25a0cd84161501fb6), ((Nat.shiftLeft 1 24322)), 0, 0, ((Nat.shiftLeft 1 24322)), ((Nat.shiftLeft 1 11121)), ((Nat.shiftLeft 1 24322)), ((Nat.shiftLeft 1 7524) ||| (Nat.shiftLeft 1 11337) ||| (Nat.shiftLeft 1 18811)), 0, 0, ((Nat.shiftLeft 1 19949)), ((Nat.shiftLeft 1 29526) ||| (Nat.shiftLeft 1 37565)), ((Nat.shiftLeft 1 19949) ||| (Nat.shiftLeft 1 24322)), 0, ((Nat.shiftLeft 1 8478) ||| (Nat.shiftLeft 1 21460)), ((Nat.shiftLeft 1 24322)), ((Nat.shiftLeft 1 24322)), ((Nat.shiftLeft 1 13153)), ((Nat.shiftLeft 1 24322)), ((Nat.shiftLeft 1 23061))], [⟨(some 2), 9107, 6, true, 6237⟩, ⟨(some 4), 6909, 0, false, 6909⟩, ⟨(some 5), 809, 0, true, 765⟩, ⟨(some 7), 26249, 9, true, 12897⟩], 0x104000400820010000028090100000000d0400200080000008010800008030008⟩, 0⟩,
  ⟨⟨6209, 0, []⟩, ⟨6209, #v[((Nat.shiftLeft 1 1964) ||| (Nat.shiftLeft 1 16476) ||| (Nat.shiftLeft 1 36608)), 0, 0, 0, 0, ((Nat.shiftLeft 1 1964) ||| (Nat.shiftLeft 1 3693) ||| (Nat.shiftLeft 1 16476)), 0, 0, ((Nat.shiftLeft 1 2506)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 9061) ||| (Nat.shiftLeft 1 36397)), ((Nat.shiftLeft 1 1964) ||| (Nat.shiftLeft 1 18048)), 0, 0, ((Nat.shiftLeft 1 1070) ||| (Nat.shiftLeft 1 1964) ||| (Nat.shiftLeft 1 3693)), ((Nat.shiftLeft 1 3693)), 0, 0, 0], [⟨(some 0), 6294, 6, false, 1270⟩, ⟨(some 1), 10522, 11, false, 2078⟩, ⟨(some 8), 36201, 3, true, 6201⟩, ⟨(some 9), 7588, 5, true, 2069⟩], 0x400800000404c0000000000000000000020000000300000000000206⟩, 0⟩,
  ⟨⟨6210, 0, []⟩, ⟨6210, #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 30451)), ((Nat.shiftLeft 1 20109)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 4), 6901, 5, false, 5847⟩], 0x200400000000000000000000⟩, 0⟩
]

private theorem mhnbReplayRows12_102_checked : mhnbReplayRows12_102.all (fun row => row.checkFast mhnbPhaseLayer11) = true := by
  decide +kernel

theorem mhnbReplayRows12_102_sound : ∀ c, (savedRawMixedLayer mhnbReplayRows12_102 c).Sound 12 c :=
  savedRawMixedLayer_sound_fast mhnbPhaseLayer11_sound mhnbReplayRows12_102_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
