module

public import Rubik.OddHTMRoutedMDMLMLayer8WithAPCQI
public import Rubik.OddHTMRoutedPhaseFusedReplay
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0

set_option Elab.async false

def apcqiReplayRows9_17 : List RawMixedReplayRow := [
  ⟨⟨1952, 0, []⟩,
    ⟨1952, rawLanesWithFallback 1952 0 #v[0, 0, 0, 0, ((Nat.shiftLeft 1 3563)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 7), 6962, 9, false, 1099⟩], 0x10000000000000⟩,
    0⟩,
  ⟨⟨1965, 0, []⟩,
    ⟨1965, rawLanesWithFallback 1965 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24415)), ((Nat.shiftLeft 1 24415)), 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 24415)), 0], [⟨(some 8), 3393, 10, false, 2387⟩], 0x800000000000000000000080100000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨1978, 0, []⟩,
    ⟨1978, rawLanesWithFallback 1978 0 #v[0, ((Nat.shiftLeft 1 13663)), (decodePositions 4 0x10c161d38c0a8480d89), ((Nat.shiftLeft 1 10541) ||| (Nat.shiftLeft 1 33132)), 0, (decodePositions 18 0x4a9388a0c112a22102c4201077650ca3c18b642fce85b37069de04b3c08b680d8a015a60279c04de009b5), ((Nat.shiftLeft 1 38811)), ((Nat.shiftLeft 1 1416)), ((Nat.shiftLeft 1 5515) ||| (Nat.shiftLeft 1 8454) ||| (Nat.shiftLeft 1 9702)), 0, ((Nat.shiftLeft 1 9600) ||| (Nat.shiftLeft 1 29576)), ((Nat.shiftLeft 1 29923) ||| (Nat.shiftLeft 1 34315)), 0, ((Nat.shiftLeft 1 26744) ||| (Nat.shiftLeft 1 27105) ||| (Nat.shiftLeft 1 38814)), 0, ((Nat.shiftLeft 1 19155) ||| (Nat.shiftLeft 1 34315)), 0, ((Nat.shiftLeft 1 28750)), ((Nat.shiftLeft 1 10013) ||| (Nat.shiftLeft 1 29901) ||| (Nat.shiftLeft 1 39459)), 0, ((Nat.shiftLeft 1 26036)), ((Nat.shiftLeft 1 32832)), 0, 0], [⟨(some 0), 1886, 0, false, 1886⟩, ⟨(some 1), 17105, 11, false, 6113⟩, ⟨(some 2), 1386, 0, false, 1386⟩, ⟨(some 3), 3781, 0, true, 2587⟩, ⟨(some 4), 4388, 7, false, 2252⟩, ⟨(some 5), 22084, 4, false, 5176⟩, ⟨(some 7), 6994, 7, true, 5441⟩, ⟨(some 8), 3378, 0, false, 3378⟩, ⟨(some 9), 32219, 2, false, 11733⟩], 0x800400004201000041000011000010100002200804039b00000442008000⟩,
    0⟩,
  ⟨⟨1987, 0, []⟩,
    ⟨1987, rawLanesWithFallback 1987 0 #v[((Nat.shiftLeft 1 14127) ||| (Nat.shiftLeft 1 14681)), 0, 0, ((Nat.shiftLeft 1 14302)), ((Nat.shiftLeft 1 14979)), ((Nat.shiftLeft 1 18300)), ((Nat.shiftLeft 1 14979)), ((Nat.shiftLeft 1 14302)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 1), 17109, 11, false, 6117⟩, ⟨(some 3), 3776, 6, false, 878⟩, ⟨(some 6), 27191, 3, false, 6401⟩, ⟨(some 8), 3371, 10, true, 2158⟩], 0x1000400220040000000010⟩,
    0⟩,
  ⟨⟨1990, 0, []⟩,
    ⟨1990, rawLanesWithFallback 1990 0 #v[((Nat.shiftLeft 1 3528)), 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3528)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3528)), 0, 0, 0], [⟨(some 2), 1374, 0, false, 1374⟩], 0x80000000000000000000000000000000000100000000000000000008⟩,
    0⟩,
  ⟨⟨1991, 0, []⟩,
    ⟨1991, rawLanesWithFallback 1991 0 #v[0, 0, 0, ((Nat.shiftLeft 1 2081) ||| (Nat.shiftLeft 1 16899) ||| (Nat.shiftLeft 1 33169)), 0, 0, 0, 0, ((Nat.shiftLeft 1 29366)), 0, (decodePositions 4 0x1032214af4210180821), 0, 0, 0, ((Nat.shiftLeft 1 2081)), 0, 0, 0, 0, ((Nat.shiftLeft 1 16899) ||| (Nat.shiftLeft 1 26787) ||| (Nat.shiftLeft 1 33169)), 0, 0, ((Nat.shiftLeft 1 2081) ||| (Nat.shiftLeft 1 19397) ||| (Nat.shiftLeft 1 29366)), 0], [⟨(some 2), 1375, 0, false, 1375⟩, ⟨(some 3), 3774, 6, false, 1226⟩, ⟨(some 4), 4383, 10, false, 1487⟩], 0xe00000004000000000000080000000000a0000100000000000005000000000⟩,
    0⟩,
  ⟨⟨1999, 0, []⟩,
    ⟨1999, rawLanesWithFallback 1999 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 33620)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 9), 32193, 8, false, 8819⟩], 0x8000000000000000000000⟩,
    0⟩,
  ⟨⟨2002, 0, []⟩,
    ⟨2002, rawLanesWithFallback 2002 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 14394)), ((Nat.shiftLeft 1 14394)), 0, ((Nat.shiftLeft 1 14394)), 0, 0, ((Nat.shiftLeft 1 14394)), 0, 0, 0, 0], [⟨(some 3), 3826, 10, false, 3387⟩], 0x200000001000004008000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2015, 0, []⟩,
    ⟨2015, rawLanesWithFallback 2015 0 #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 8089)), 0, 0, 0, 0, ((Nat.shiftLeft 1 19378)), 0, ((Nat.shiftLeft 1 33531)), 0], [⟨(some 1), 17063, 11, false, 5865⟩, ⟨(some 3), 3839, 10, false, 1257⟩, ⟨(some 5), 22170, 3, false, 1117⟩], 0x100000100000000000000800000000000000000000000000000000000000000⟩,
    0⟩,
  ⟨⟨2025, 0, []⟩,
    ⟨2025, rawLanesWithFallback 2025 0 #v[0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3227)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3227)), 0, 0, 0], [⟨(some 2), 1329, 1, true, 1089⟩, ⟨(some 7), 7058, 8, true, 1318⟩], 0x1000000000000000000000000000000000080000000000000000000000⟩,
    0⟩,
  ⟨⟨2026, 0, []⟩,
    ⟨2026, rawLanesWithFallback 2026 0 #v[0, 0, 0, 0, 0, 0, 0, ((Nat.shiftLeft 1 3533)), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [⟨(some 6), 27222, 14, false, 5254⟩], 0x1000000000000000000000⟩,
    0⟩,
  ⟨⟨2039, 0, []⟩,
    ⟨2039, rawLanesWithFallback 2039 0 #v[0, 0, (decodePositions 4 0xf1b61e1f031a581111), 0, ((Nat.shiftLeft 1 14380) ||| (Nat.shiftLeft 1 31035)), ((Nat.shiftLeft 1 2942)), ((Nat.shiftLeft 1 29419) ||| (Nat.shiftLeft 1 37480)), 0, 0, ((Nat.shiftLeft 1 4369)), 0, 0, ((Nat.shiftLeft 1 1661)), 0, 0, ((Nat.shiftLeft 1 1661)), 0, ((Nat.shiftLeft 1 31035)), ((Nat.shiftLeft 1 31314)), 0, 0, ((Nat.shiftLeft 1 30844) ||| (Nat.shiftLeft 1 30861)), ((Nat.shiftLeft 1 9805) ||| (Nat.shiftLeft 1 18168)), 0], [⟨(some 0), 1828, 0, false, 1828⟩, ⟨(some 1), 17150, 11, false, 6346⟩, ⟨(some 2), 1343, 0, false, 1343⟩, ⟨(some 7), 7067, 0, false, 7067⟩, ⟨(some 9), 32276, 6, true, 6814⟩], 0x10108100000100002000010000000080000000100000000a0000400102800000⟩,
    0⟩
]

private theorem apcqiReplayRows9_17_checked : apcqiReplayRows9_17.all (fun row => row.checkFused mdmlmPhaseLayer8WithAPCQI) = true := by
  decide +kernel

theorem apcqiReplayRows9_17_sound : ∀ c, (savedRawMixedLayer apcqiReplayRows9_17 c).Sound 9 c :=
  savedRawMixedLayer_sound_fused mdmlmPhaseLayer8WithAPCQI_sound apcqiReplayRows9_17_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
