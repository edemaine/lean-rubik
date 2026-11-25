module

public import Rubik.OddHTMKernelFixedCounts
import Mathlib.Tactic

/-! The recorded fixed-key counts for each axial symmetry. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

def edgeCensus : Vector Nat 16 := #v[408620, 382, 24, 360, 24, 382, 248, 248, 1690, 408, 248, 1690, 248, 1348, 24, 24]
def twistCensus : Vector Nat 16 := #v[2187, 27, 3, 27, 3, 27, 27, 27, 81, 81, 9, 81, 9, 81, 9, 9]

def checkCensus (i : Fin 16) : Bool :=
  (countedEdgesFor i == edgeCensus[i.val]) && (countedTwistsFor i == twistCensus[i.val])

end Rubik.Cube.Odd.HTM.KernelCover
