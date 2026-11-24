module

public import Rubik.Network
public meta import Rubik.Network
import Rubik.NetworkBitmap

/-! The three binary splitters of permnet61, transcribed from Appendix F.
Indices are the paper's representative Speffz positions. -/

@[expose] public section

namespace Rubik.Network

/-- Table F.1, with each orbit permutation written as transpositions in execution order. -/
def split24to8 : List (List (Fin 24 × Fin 24)) :=
  [[(3, 15), (3, 21), (3, 12), (3, 18), (3, 20), (3, 7)],
   [(2, 17), (2, 5), (2, 11), (2, 12), (2, 22), (2, 18)],
   [(1, 11), (1, 21), (1, 17), (4, 10), (4, 15), (4, 18)],
   [(1, 18), (1, 21), (1, 10), (2, 14), (2, 20), (2, 6)],
   [(3, 7), (3, 23), (3, 15), (6, 11), (6, 12), (6, 19)],
   [(1, 7), (1, 21), (1, 13), (6, 9), (6, 14), (6, 17)],
   [(0, 11), (0, 20), (0, 19), (5, 18), (5, 13), (5, 8)],
   [(0, 12), (0, 20), (0, 4), (1, 10), (1, 23), (1, 16)],
   [(2, 7), (2, 23), (2, 14), (3, 16), (3, 22), (3, 11)],
   [(0, 5), (0, 21), (0, 15), (6, 9), (6, 14), (6, 19)],
   [(0, 6), (0, 20), (0, 14), (3, 8), (3, 21), (3, 16)],
   [(0, 12), (0, 13), (6, 7), (6, 22)],
   [(2, 3), (2, 20), (2, 14), (2, 7)],
   [(3, 4), (3, 10), (13, 16), (13, 21)],
   [(0, 12), (0, 6)],
   [(3, 6), (3, 11), (12, 17), (12, 21)],
   [(1, 14), (1, 19), (4, 9), (4, 23)],
   [(2, 18), (2, 5), (8, 15), (8, 20)],
   [(1, 4), (1, 9)],
   [(5, 17), (5, 20)],
   [(2, 23), (2, 3)],
   [(3, 21), (11, 17)],
   [(1, 8), (1, 4), (14, 23), (14, 16)],
   [(6, 22), (6, 13)]]

/-- Table F.2, with each orbit permutation written as transpositions in execution order. -/
def split16to8 : List (List (Fin 16 × Fin 16)) :=
  [[(0, 10), (0, 12), (0, 3), (0, 4), (0, 9), (0, 7)],
   [(0, 4), (0, 5), (0, 12), (0, 9), (0, 3), (0, 10)],
   [(0, 9), (0, 1), (0, 7), (0, 3), (0, 15), (0, 11)],
   [(5, 9), (5, 12), (7, 10), (7, 11)],
   [(0, 15), (0, 10), (0, 1), (0, 3), (0, 6), (0, 4)],
   [(5, 7), (5, 9), (10, 11), (10, 12)],
   [(0, 12), (3, 7)],
   [(1, 11), (5, 15)],
   [(2, 11), (2, 15)],
   [(3, 12), (3, 8)],
   [(0, 7), (0, 12)],
   [(1, 5), (1, 14)],
   [(1, 4), (1, 9)],
   [(5, 14), (5, 15)],
   [(2, 6), (2, 10)],
   [(7, 12), (7, 13)]]

/-- Table F.3, with each orbit permutation written as transpositions in execution order. -/
def split8to4 : List (List (Fin 8 × Fin 8)) :=
  [[(1, 2), (1, 4)],
   [(2, 7), (2, 6)],
   [(1, 6), (2, 7)],
   [(0, 6), (0, 7)],
   [(1, 2), (1, 4)],
   [(1, 2), (1, 5)],
   [(3, 6), (3, 7)]]

/-- The networks have 24, 16, and 7 stages, giving 61 stages when the
last network is used on each of the three two-face groups. -/
theorem permnet61_length :
    split24to8.length + split16to8.length + 3 * split8to4.length = 61 := by decide


/-- Every placement of four selected colors among eight wires can be routed to
the first four wires by selecting stages from Table F.3. -/
theorem split8to4_correct (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    CanSolve (bitNetwork split8to4) (15 : BitVec 8) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Table F.2 separates any eight selected wires from the other eight. -/
theorem split16to8_correct (x : BitVec 16) (hx : x.cpop.toNat = 8) :
    CanSolve (bitNetwork split16to8) (255 : BitVec 16) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Table F.1 separates any eight selected wires from the other sixteen. -/
theorem split24to8_correct (x : BitVec 24) (hx : x.cpop.toNat = 8) :
    CanSolve (bitNetwork split24to8) (255 : BitVec 24) x := by
  apply canSolve_of_bitmap_eq ?_ hx
  decide +kernel

end Rubik.Network
