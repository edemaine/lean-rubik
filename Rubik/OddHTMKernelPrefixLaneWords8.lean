module

public import Rubik.OddHTMKernelPrefixLaneWords8Part0
public import Rubik.OddHTMKernelPrefixLaneWords8Part1
public import Rubik.OddHTMKernelPrefixLaneWords8Part2
public import Rubik.OddHTMKernelPrefixLaneWords8Part3
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def prefixLaneWordLayer8 : Fin 40320 → RawLanes :=
  (chooseLaneWordRows 3446 (chooseLaneWordRows 1259 (savedLaneWordRows prefixLaneWordRows8_0) (savedLaneWordRows prefixLaneWordRows8_1)) (chooseLaneWordRows 7625 (savedLaneWordRows prefixLaneWordRows8_2) (savedLaneWordRows prefixLaneWordRows8_3)))

theorem prefixLaneWordLayer8_sound : ∀ c, RawLaneSound 8 c (prefixLaneWordLayer8 c) :=
  (chooseLaneWordRows_sound (chooseLaneWordRows_sound prefixLaneWordRows8_0_sound prefixLaneWordRows8_1_sound) (chooseLaneWordRows_sound prefixLaneWordRows8_2_sound prefixLaneWordRows8_3_sound))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
