module

public import Rubik.OddHTMKernelCosetCornerCover
import Mathlib.Tactic

/-! Ten depth-four cosets enter the subgroup in four turns at the same four positions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

structure DepthFourAHAGCase where
  base : List (Fin 18)
  entries : Vector (List (Fin 18)) 4

def depthFourAHAGCase (i : Fin 10) : DepthFourAHAGCase :=
  (#v[
    ⟨[0, 7, 0, 6], #v[[8, 2, 7, 2], [8, 2, 7, 0], [8, 3, 13, 5], [8, 3, 13, 3]]⟩,
    ⟨[0, 7, 0, 8], #v[[6, 2, 7, 2], [6, 2, 7, 0], [6, 3, 13, 5], [6, 3, 13, 3]]⟩,
    ⟨[0, 7, 0, 9], #v[[11, 2, 7, 2], [11, 2, 7, 0], [11, 3, 13, 5], [11, 3, 13, 3]]⟩,
    ⟨[0, 7, 0, 10], #v[[10, 2, 7, 2], [10, 2, 7, 0], [10, 3, 13, 5], [10, 3, 13, 3]]⟩,
    ⟨[0, 7, 0, 11], #v[[9, 2, 7, 2], [9, 2, 7, 0], [9, 3, 13, 5], [9, 3, 13, 3]]⟩,
    ⟨[0, 7, 0, 16], #v[[16, 2, 7, 2], [16, 2, 7, 0], [16, 3, 13, 5], [16, 3, 13, 3]]⟩,
    ⟨[0, 7, 3, 12], #v[[14, 5, 7, 2], [14, 5, 7, 0], [14, 0, 13, 5], [14, 0, 13, 3]]⟩,
    ⟨[0, 7, 3, 14], #v[[12, 5, 7, 2], [12, 5, 7, 0], [12, 0, 13, 5], [12, 0, 13, 3]]⟩,
    ⟨[0, 7, 3, 15], #v[[17, 5, 7, 2], [17, 5, 7, 0], [17, 0, 13, 5], [17, 0, 13, 3]]⟩,
    ⟨[0, 7, 3, 17], #v[[15, 5, 7, 2], [15, 5, 7, 0], [15, 0, 13, 5], [15, 0, 13, 3]]⟩
  ] : Vector DepthFourAHAGCase 10)[i.val]

def depthFourAHAGShift (j : Fin 4) : List (Fin 10) :=
  (#v[[], [0], [3, 0, 8, 0, 3, 0, 8], [3, 1, 8, 1, 3, 1, 8, 0]] : Vector (List (Fin 10)) 4)[j.val]

def depthFourAHAGEntry (i : Fin 10) (j : Fin 4) : CosetEntryWord :=
  ⟨(depthFourAHAGCase i).entries[j.val], depthFourAHAGShift j⟩

theorem depthFourAHAGEntry_length (i : Fin 10) (j : Fin 4) :
    (depthFourAHAGEntry i j).moves.length = 4 := by
  fin_cases i <;> fin_cases j <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem depthFourAHAGEntry_checked (i : Fin 10) (j : Fin 4) :
    (depthFourAHAGEntry i j).check (depthFourAHAGCase i).base = true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem depthFourAHAGEntry_hit (i : Fin 10) (j : Fin 4) :
    CosetHit (eval action ((depthFourAHAGCase i).base.map turnAt)) 4
      (routedPhaseWord (depthFourAHAGShift j)).val := by
  rw [← depthFourAHAGEntry_length i j]
  exact CosetEntryWord.hit (depthFourAHAGEntry_checked i j)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
