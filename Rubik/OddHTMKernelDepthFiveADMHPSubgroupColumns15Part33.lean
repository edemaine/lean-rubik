module

public import Rubik.OddHTMKernelSubgroupSolutionColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPSubgroupColumns15Part33 : List SubgroupSolutionColumn := [
  ⟨⟨1187, 1582, #v[
    (15, 0x1da68248b219a881104), (15, 0x1da6821a622c2823524), (15, 0x1da6821a6219a881104),
    (15, 0x1dab2202b09a0923524), (15, 0x1dab220266982823524), (15, 0x1da6821ab6982981104),
    (15, 0x1dab225a6219a881104), (15, 0x202d53570440ed225a7), (15, 0x1dab225a622c2823524),
    (15, 0x2a066a4266982981104), (15, 0x1da68248682da881104), (15, 0x1da6821a622c2981104)
  ]⟩, 0xba7458d19f50⟩,
  ⟨⟨1187, 16698, #v[
    (15, 0x11a62182d0a08881da4), (15, 0x11a88202d09a0681da4), (15, 0x19a4484c4311105c087),
    (15, 0x11ab69da14c0886c10d), (15, 0x11a621c8d440886c10d), (15, 0x2c2d4c1615c1013342a),
    (15, 0x11a8825a46ae0681da4), (15, 0x11a62182d0a6096a9a4), (15, 0x11a622830491a80912d),
    (15, 0x19a44856d5852434087), (15, 0x19a4484c4311213342a), (15, 0x11a622830491a96c10d)
  ]⟩, 0x9af443d19f50⟩,
  ⟨⟨1187, 25009, #v[
    (14, 0x8d340cd2351049150), (14, 0x8d3416168504404f0), (14, 0x8d4050d234c1584f0),
    (14, 0x90435218056d590f0), (14, 0x1a9220902188822830), (14, 0x8d4050d23570304f0),
    (14, 0x8d340cd2352141150), (14, 0x1a609c2d3402909104), (14, 0x8d341616853049150),
    (14, 0x8d4052481161584f0), (14, 0x8d40524810cd31150), (14, 0x9043510240cd590f0)
  ]⟩, 0x458bbcd19f50⟩
]

private theorem depthFiveADMHPSubgroupColumns15Part33_checked :
    depthFiveADMHPSubgroupColumns15Part33.all (SubgroupSolutionColumn.check 15) = true := by
  decide +kernel

theorem depthFiveADMHPSubgroupColumns15Part33_sound : ∀ c, RawColumnSound 15 c (savedSubgroupSolutionColumns depthFiveADMHPSubgroupColumns15Part33 c) :=
  savedSubgroupSolutionColumns_sound depthFiveADMHPSubgroupColumns15Part33_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
