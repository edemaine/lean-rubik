module

public import Rubik.OddHTMKernelCosetCornerCover
import Mathlib.Tactic

/-! The four-turn entries for the coset represented by the face-turn codes `[0, 3, 12, 0]`. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def depthFourADMA : List (Fin 18) := [0, 3, 12, 0]

def depthFourADMAEntry (i : Fin 8) : CosetEntryWord :=
  (#v[
    ⟨[2, 14, 5, 2], []⟩,
    ⟨[2, 12, 5, 2], [3, 8, 0, 3, 0, 8, 0, 3, 0]⟩,
    ⟨[2, 14, 3, 2], [1]⟩,
    ⟨[2, 12, 3, 2], [3, 1, 8, 1, 3, 1, 8, 3]⟩,
    ⟨[2, 14, 5, 0], [0]⟩,
    ⟨[2, 12, 5, 0], [3, 0, 8, 0, 3, 0, 8, 3]⟩,
    ⟨[2, 14, 3, 0], [0, 1]⟩,
    ⟨[2, 12, 3, 0], [6, 8, 1, 3, 0, 9, 0, 3, 0]⟩
  ] : Vector CosetEntryWord 8)[i.val]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem depthFourADMAEntry_checked (i : Fin 8) :
    (depthFourADMAEntry i).check depthFourADMA = true := by
  fin_cases i <;> decide +kernel

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
