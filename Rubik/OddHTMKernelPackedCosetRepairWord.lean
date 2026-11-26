module

public import Rubik.OddHTMKernelCosetSolutionWords

/-! Decode a saved word and its position within a fixed corner row. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

/-- The record contains the length, five bits per turn, the lane rank, and the edge rank. -/
def decodePackedCosetRepairWord (corner : Fin 40320) (record : Nat) : CosetSolutionWord :=
  let edge : Fin 40320 := ⟨(record >>> 109) % 40320, Nat.mod_lt _ (by decide)⟩
  let lane : Fin 12 := ⟨((record >>> 105) &&& 15) % 12, Nat.mod_lt _ (by decide)⟩
  ⟨(corner, edge, lane), record % 32, (record >>> 5) &&& (2 ^ 100 - 1)⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
