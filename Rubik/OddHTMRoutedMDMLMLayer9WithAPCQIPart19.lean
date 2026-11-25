module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_19 : List RawMixedReplayRow := [
  ⟨⟨2143, 0, []⟩,
    ⟨2143, rawLanesWithFallback 2143 0 #v[((Nat.shiftLeft 1 30596)), 0, 0, ((Nat.shiftLeft 1 30596)), ((Nat.shiftLeft 1 33629)), ((Nat.shiftLeft 1 30596)), 0, ((Nat.shiftLeft 1 30596)), 0, ((Nat.shiftLeft 1 3458)), 0, 0, 0, ((Nat.shiftLeft 1 33605)), ((Nat.shiftLeft 1 13805)), 0, ((Nat.shiftLeft 1 3051) ||| (Nat.shiftLeft 1 9719) ||| (Nat.shiftLeft 1 30596)), 0, 0, 0, ((Nat.shiftLeft 1 34137)), 0, ((Nat.shiftLeft 1 3110)), 0], [⟨(some 2), 918, 0, false, 918⟩, ⟨(some 3), 3702, 10, false, 2905⟩, ⟨(some 4), 4807, 15, true, 1182⟩, ⟨(some 5), 22315, 12, false, 2039⟩, ⟨(some 6), 27347, 9, false, 7067⟩, ⟨(some 7), 7181, 8, true, 927⟩], 0x400001000000000002800004004000000000400000400000402008000000008⟩,
    0⟩,
  ⟨⟨2156, 0, []⟩,
    ⟨2156, rawLanesWithFallback 2156 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 6176)), 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 3), 3713, 10, false, 2217⟩], 0x2000000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2158, 0, []⟩,
    ⟨2158, rawLanesWithFallback 2158 0 #v[0, ((Nat.shiftLeft 1 1044) ||| (Nat.shiftLeft 1 3759) ||| (Nat.shiftLeft 1 5920)), ((Nat.shiftLeft 1 6208) ||| (Nat.shiftLeft 1 9547) ||| (Nat.shiftLeft 1 35493)), ((Nat.shiftLeft 1 25755)), 0, ((Nat.shiftLeft 1 31266)), ((Nat.shiftLeft 1 3759) ||| (Nat.shiftLeft 1 35493)), 0, ((Nat.shiftLeft 1 2969) ||| (Nat.shiftLeft 1 18556) ||| (Nat.shiftLeft 1 31145)), ((Nat.shiftLeft 1 6208)), ((Nat.shiftLeft 1 8006)), 0, ((Nat.shiftLeft 1 6208) ||| (Nat.shiftLeft 1 9390)), ((Nat.shiftLeft 1 7299) ||| (Nat.shiftLeft 1 9093) ||| (Nat.shiftLeft 1 28617)), ((Nat.shiftLeft 1 25755) ||| (Nat.shiftLeft 1 28521)), 0, ((Nat.shiftLeft 1 9081)), ((Nat.shiftLeft 1 35493)), (decodePositions 6 0x3d4d8538707fea0ebc012a581840), ((Nat.shiftLeft 1 8006)), ((Nat.shiftLeft 1 18569)), ((Nat.shiftLeft 1 5920)), ((Nat.shiftLeft 1 3654) ||| (Nat.shiftLeft 1 7299) ||| (Nat.shiftLeft 1 8825)), 0], [⟨(some 0), 1709, 10, true, 1312⟩, ⟨(some 1), 17182, 14, true, 1312⟩, ⟨(some 2), 927, 0, false, 927⟩, ⟨(some 4), 4822, 15, true, 1422⟩, ⟨(some 5), 22296, 12, true, 1422⟩, ⟨(some 7), 7186, 5, false, 927⟩, ⟨(some 8), 3310, 0, true, 946⟩, ⟨(some 9), 32308, 12, true, 12866⟩], 0x1018040044018188000200080a01202000800010060001200200040041890000⟩,
    0⟩,
  ⟨⟨2209, 0, []⟩,
    ⟨2209, rawLanesWithFallback 2209 0 #v[0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2197) ||| (Nat.shiftLeft 1 6577) ||| (Nat.shiftLeft 1 6696)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 8), 2179, 13, true, 32⟩], 0x8000000000000000000⟩,
    0⟩,
  ⟨⟨2228, 0, []⟩,
    ⟨2228, rawLanesWithFallback 2228 0 #v[((Nat.shiftLeft 1 843)), 0, 0, ((Nat.shiftLeft 1 843)), 0, ((Nat.shiftLeft 1 843)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 843)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 2), 2698, 10, true, 2301⟩, ⟨(some 7), 5085, 13, true, 2301⟩], 0x80000000000000000000000400001000000008⟩,
    0⟩,
  ⟨⟨2231, 0, []⟩,
    ⟨2231, rawLanesWithFallback 2231 0 #v[0, ((Nat.shiftLeft 1 39819)), ((Nat.shiftLeft 1 114)), 0, ((Nat.shiftLeft 1 2181) ||| (Nat.shiftLeft 1 17232) ||| (Nat.shiftLeft 1 37664)), 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 2379) ||| (Nat.shiftLeft 1 17392)), 0, ((Nat.shiftLeft 1 19481)), ((Nat.shiftLeft 1 22465)), 0, ((Nat.shiftLeft 1 2181)), 0, ((Nat.shiftLeft 1 2181) ||| (Nat.shiftLeft 1 17051)), 0, 0, 0, 0, 0, 0], [⟨(some 2), 2694, 6, false, 918⟩, ⟨(some 3), 2830, 10, false, 1343⟩, ⟨(some 4), 2343, 10, false, 2039⟩, ⟨(some 5), 23111, 13, false, 2039⟩, ⟨(some 6), 25271, 13, false, 1343⟩], 0x400001000000401000018000000000000000c000020008000⟩,
    0⟩,
  ⟨⟨2232, 0, []⟩,
    ⟨2232, rawLanesWithFallback 2232 0 #v[0, ((Nat.shiftLeft 1 16577)), (decodePositions 6 0x4b21088560f9cc1b558206080700), 0, 0, 0, ((Nat.shiftLeft 1 16577)), ((Nat.shiftLeft 1 15981)), 0, 0, 0, ((Nat.shiftLeft 1 16577)), 0, 0, 0, 0, ((Nat.shiftLeft 1 15981)), 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4388, 7, false, 2252⟩, ⟨(some 1), 17592, 6, false, 2252⟩], 0x200000000000008000000000040100000000000802000⟩,
    0⟩,
  ⟨⟨2239, 0, []⟩,
    ⟨2239, rawLanesWithFallback 2239 0 #v[(decodePositions 5 0x853b0dd8a0a26408d08056d), 0, (decodePositions 4 0xd7d81abec1800006d3), 0, 0, ((Nat.shiftLeft 1 21977) ||| (Nat.shiftLeft 1 28344)), ((Nat.shiftLeft 1 25441)), 0, ((Nat.shiftLeft 1 31639)), 0, 0, 0, ((Nat.shiftLeft 1 4493) ||| (Nat.shiftLeft 1 30841)), 0, 0, 0, 0, ((Nat.shiftLeft 1 31653)), ((Nat.shiftLeft 1 31653)), 0, ((Nat.shiftLeft 1 26882)), 0, 0, 0], [⟨(some 0), 4384, 7, true, 1449⟩, ⟨(some 1), 17599, 3, true, 7412⟩, ⟨(some 8), 2248, 0, false, 2248⟩, ⟨(some 9), 31279, 5, false, 8156⟩], 0x20000080100000000000006000000004000008010200000001800406⟩,
    0⟩,
  ⟨⟨2243, 0, []⟩,
    ⟨2243, rawLanesWithFallback 2243 0 #v[0, ((Nat.shiftLeft 1 21394) ||| (Nat.shiftLeft 1 34752)), 0, 0, (decodePositions 4 0x1353019f580891807e1), 0, 0, 0, 0, (decodePositions 5 0x9a9811cd619f5820f003593), 0, ((Nat.shiftLeft 1 23297) ||| (Nat.shiftLeft 1 34118)), (decodePositions 4 0x10f80215140bd801123), 0, 0, ((Nat.shiftLeft 1 4387)), 0, ((Nat.shiftLeft 1 23464) ||| (Nat.shiftLeft 1 39576)), 0, 0, 0, ((Nat.shiftLeft 1 7056) ||| (Nat.shiftLeft 1 21394)), 0, ((Nat.shiftLeft 1 23297))], [⟨(some 0), 4383, 10, false, 1487⟩, ⟨(some 1), 17603, 8, false, 7007⟩, ⟨(some 2), 2747, 0, false, 2747⟩, ⟨(some 3), 2771, 10, true, 2638⟩, ⟨(some 4), 2288, 9, true, 918⟩, ⟨(some 6), 25283, 2, false, 2158⟩, ⟨(some 8), 2247, 13, false, 2243⟩], 0x4000090000000004200002000000026024001060000000000020a00000102000⟩,
    0⟩,
  ⟨⟨2248, 0, []⟩,
    ⟨2248, rawLanesWithFallback 2248 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 1762)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4375, 7, true, 2996⟩], 0x4000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2252, 0, []⟩,
    ⟨2252, rawLanesWithFallback 2252 0 #v[0, ((Nat.shiftLeft 1 2063) ||| (Nat.shiftLeft 1 3681) ||| (Nat.shiftLeft 1 31735)), ((Nat.shiftLeft 1 18697) ||| (Nat.shiftLeft 1 33919) ||| (Nat.shiftLeft 1 39617)), (decodePositions 8 0x137f61d6b039bb86fb507f7606a60043780816), 0, 0, ((Nat.shiftLeft 1 17180) ||| (Nat.shiftLeft 1 19146)), 0, 0, 0, (decodePositions 9 0x80bf0baa2166ec2baa0332f02e7005b4404c780816), ((Nat.shiftLeft 1 17180) ||| (Nat.shiftLeft 1 39617)), 0, 0, (decodePositions 4 0xdcee12fe81573019aa), ((Nat.shiftLeft 1 39617)), 0, 0, ((Nat.shiftLeft 1 18697) ||| (Nat.shiftLeft 1 39617)), ((Nat.shiftLeft 1 25721) ||| (Nat.shiftLeft 1 29669)), 0, ((Nat.shiftLeft 1 2063) ||| (Nat.shiftLeft 1 18453) ||| (Nat.shiftLeft 1 31735)), 0, ((Nat.shiftLeft 1 16025))], [⟨(some 0), 4368, 4, false, 20⟩, ⟨(some 1), 17612, 0, false, 17612⟩, ⟨(some 2), 2756, 10, true, 2587⟩, ⟨(some 4), 2297, 10, false, 1978⟩, ⟨(some 5), 23132, 7, true, 2587⟩, ⟨(some 7), 5133, 7, false, 1978⟩, ⟨(some 8), 2232, 0, false, 2232⟩, ⟨(some 9), 31292, 1, false, 20108⟩], 0x400020200008012000000201808000008118080000000100000000c9542200000⟩,
    0⟩,
  ⟨⟨2263, 0, []⟩,
    ⟨2263, rawLanesWithFallback 2263 0 #v[0, ((Nat.shiftLeft 1 7431)), ((Nat.shiftLeft 1 28540)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 0), 4360, 7, true, 1467⟩, ⟨(some 1), 17623, 3, true, 7772⟩], 0x1001000⟩,
    0⟩
]

private theorem apcqiReplayRows9_19_checked : apcqiReplayRows9_19.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_19_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_19 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_19_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
