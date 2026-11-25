module

public import Rubik.OddHTMKernelDepthFiveAPCQIEntries
import Mathlib.Tactic

/-! The thirteen APCQI entries use a table of middle-edge ranks shared by all five cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def apcqiMiddleRoutes : Vector (Vector (Fin 24) 24) 13 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[1, 0, 5, 4, 3, 2, 7, 6, 11, 10, 9, 8, 19, 18, 23, 22, 21, 20, 13, 12, 17, 16, 15, 14],
  #v[12, 13, 14, 15, 16, 17, 8, 9, 6, 7, 11, 10, 0, 1, 2, 3, 4, 5, 19, 18, 23, 22, 21, 20],
  #v[14, 15, 12, 13, 17, 16, 2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 23, 22, 19, 18, 20, 21],
  #v[2, 3, 0, 1, 5, 4, 14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 20, 21, 18, 19, 23, 22],
  #v[5, 4, 1, 0, 2, 3, 23, 22, 19, 18, 20, 21, 11, 10, 7, 6, 8, 9, 17, 16, 13, 12, 14, 15],
  #v[16, 17, 15, 14, 12, 13, 21, 20, 22, 23, 19, 18, 4, 5, 3, 2, 0, 1, 11, 10, 7, 6, 8, 9],
  #v[14, 15, 12, 13, 17, 16, 2, 3, 0, 1, 5, 4, 6, 7, 8, 9, 10, 11, 23, 22, 19, 18, 20, 21],
  #v[17, 16, 13, 12, 14, 15, 20, 21, 18, 19, 23, 22, 10, 11, 9, 8, 6, 7, 5, 4, 1, 0, 2, 3],
  #v[12, 13, 14, 15, 16, 17, 8, 9, 6, 7, 11, 10, 0, 1, 2, 3, 4, 5, 19, 18, 23, 22, 21, 20],
  #v[2, 3, 0, 1, 5, 4, 14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 20, 21, 18, 19, 23, 22],
  #v[5, 4, 1, 0, 2, 3, 23, 22, 19, 18, 20, 21, 11, 10, 7, 6, 8, 9, 17, 16, 13, 12, 14, 15],
  #v[23, 22, 19, 18, 20, 21, 5, 4, 1, 0, 2, 3, 7, 6, 11, 10, 9, 8, 14, 15, 12, 13, 17, 16]
]

def apcqiMiddlePull (j : Fin 13) (m : Fin 24) : Fin 24 :=
  apcqiMiddleRoutes[j.val][m.val]

private def checkAPCQIMiddlePull (j : Fin 13) : Bool :=
  (List.finRange 24).all fun m =>
    apcqiMiddlePull j m == (step (routedPhaseWord (depthFiveAPCQIShift j)) (0, 0, m)).2.2

private theorem apcqiMiddlePull_checked (j : Fin 13) : checkAPCQIMiddlePull j = true := by
  fin_cases j <;> decide +kernel

theorem apcqiMiddlePull_valid (i : Fin 5) (j : Fin 13) (m : Fin 24) :
    apcqiMiddlePull j m = (step (routedPhaseWord (depthFiveAPCQIEntry i j).shift) (0, 0, m)).2.2 :=
  beq_iff_eq.mp (List.all_eq_true.mp (apcqiMiddlePull_checked j) m (List.mem_finRange m))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
