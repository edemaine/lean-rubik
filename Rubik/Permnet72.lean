module

public import Rubik.Network
public meta import Rubik.Network
import Rubik.NetworkBitmap
import Rubik.Permnet72Witnesses
import Rubik.TernaryWitness
import Mathlib.Tactic

/-! The 24-to-12 and 12-to-4 stages of permnet72, from §4.8. -/

@[expose] public section

namespace Rubik.Network

def split24to12 : List (List (Fin 24 × Fin 24)) :=
  [[(10, 17), (10, 13)],
   [(1, 12), (1, 17)],
   [(4, 13), (4, 21)],
   [(6, 15), (6, 21)],
   [(11, 22), (11, 12)],
   [(10, 14), (10, 18)],
   [(6, 22), (6, 14)],
   [(11, 19), (11, 18)],
   [(9, 22), (9, 18)],
   [(9, 12), (9, 15)],
   [(2, 14), (2, 15)],
   [(8, 13), (8, 19)],
   [(8, 22), (8, 17)],
   [(6, 19), (6, 12)],
   [(8, 21), (8, 20)],
   [(11, 13), (11, 16)],
   [(11, 12), (11, 17)],
   [(11, 14), (11, 19)],
   [(10, 22), (10, 14)],
   [(2, 17), (2, 21)],
   [(4, 17), (4, 14)],
   [(1, 14), (1, 13)],
   [(6, 12), (6, 20)],
   [(10, 15), (10, 16)],
   [(7, 17), (7, 13)],
   [(1, 17), (1, 18)],
   [(11, 17), (11, 23)],
   [(8, 17), (8, 15)],
   [(9, 14), (9, 15)],
   [(0, 21), (0, 12)],
   [(5, 12), (5, 15)],
   [(3, 23), (3, 15)]]

def split12to4 : List (List (Fin 12 × Fin 12)) :=
  [[(0, 1), (0, 11)],
   [(2, 3), (2, 11)],
   [(0, 7), (0, 6)],
   [(1, 6), (1, 2)],
   [(1, 7), (1, 4)],
   [(6, 11), (6, 10)],
   [(2, 3), (2, 6)],
   [(1, 2), (1, 5)],
   [(0, 8), (0, 9)],
   [(4, 10), (4, 11)],
   [(6, 7), (6, 9)],
   [(5, 9), (5, 8)],
   [(0, 1), (0, 8)],
   [(2, 9), (2, 10)],
   [(4, 8), (4, 9)],
   [(2, 3), (2, 8)],
   [(0, 10), (0, 11)],
   [(2, 3), (2, 6)],
   [(1, 7), (1, 2)],
   [(0, 4), (0, 5)]]

/-- The initial split has 32 stages and the two three-color sorts have 20 each. -/
theorem permnet72_length : split24to12.length + 2 * split12to4.length = 72 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem split24to12_correct (x : BitVec 24) (hx : x.cpop.toNat = 12) :
    CanSolve (bitNetwork split24to12) (4095 : BitVec 24) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem permnet72TernaryWitnessMasks :
    keysBitmap (permnet72TernaryWitnesses.toList.flatten.map (fun r => BitVec.ofNat 12 r.1)) =
      weightBitmap 12 4 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem permnet72TernaryWitnessBatch (i : Fin 33) :
    (permnet72TernaryWitnesses[i].all (verifyTernaryRow split12to4 (15, 240) 4 70)) = true := by
  fin_cases i <;> decide +kernel

theorem split12to4_correct (x y : BitVec 12) (hx : x.cpop.toNat = 4)
    (hy : y.cpop.toNat = 4) (hxy : x &&& y = 0) :
    CanSolve (pairNetwork split12to4) ((15 : BitVec 12), (240 : BitVec 12)) (x, y) :=
  ternaryWitnessGroups_correct split12to4 (15, 240) 4 4 70 permnet72TernaryWitnesses
    permnet72TernaryWitnessMasks permnet72TernaryWitnessBatch x y hx hy hxy

end Rubik.Network
