module

public import Rubik.Slotnet61Routing

/-! The splitters and eight-wire finishers of the lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Read backwards with the off branches relabeled to the identity. In each
twelve-wire block, three switches choose a representative and three translate
its eight-wire part. Interleave two XOR translations on one quartet
with a four-cycle and its square on the other. The second quartet's
unique marked or missing wire reveals the rotation. Undo its final
exchanges with the first quartet to read the translation. This order
lets the switches mix the octets while preserving all 65,536 cuts.
Four of the six representative switches reorder wires within cuts to help
the finisher. -/
def refinedSplit24 : List (SwapOptions 24) := [
  chooseSwaps [(4, 20), (4, 6), (4, 18)] [(2, 3), (2, 11), (2, 14)],
  chooseSwaps [(7, 12), (7, 23), (7, 9)] [(13, 21), (13, 22), (13, 14)],
  chooseSwaps [(6, 18), (6, 21), (6, 15)] [(11, 19), (11, 12), (11, 14)],
  chooseSwaps [(4, 22), (4, 12), (4, 17)] [(0, 10), (0, 6), (0, 3)],
  chooseSwaps [(2, 6), (2, 12), (2, 16)] [(1, 20), (1, 19), (1, 14)],
  chooseSwaps [(1, 23), (1, 13), (1, 9)] [(0, 11), (0, 19), (0, 22)],
  chooseSwaps [(2, 3), (2, 15), (2, 16)] [(5, 6), (5, 17), (5, 10)],
  chooseSwaps [(12, 13), (12, 19), (12, 14)] [(0, 10), (0, 17), (0, 1)],
  chooseSwaps [(0, 17), (13, 14)] [(1, 10), (12, 19)],
  chooseSwaps [(2, 15), (3, 16)] [(11, 19), (12, 17)],
  chooseSwaps [(7, 21), (7, 18), (7, 8)] [(1, 13), (1, 10), (1, 14)],
  chooseSwaps [(2, 19), (5, 21)] [(3, 17), (12, 16)],
  chooseSwaps [(6, 22), (18, 19)] [(0, 23), (7, 21)],
  chooseSwaps [(0, 19), (18, 23)] [(6, 21), (7, 22)],
  chooseSwaps [(6, 18), (21, 23)] [(0, 7), (19, 22)],
  chooseSwaps [(5, 9), (8, 11)] [(2, 4), (15, 20)],
  chooseSwaps [(4, 20), (5, 8)] [(2, 15), (9, 11)],
  chooseSwaps [(2, 5), (8, 15)] [(4, 9), (11, 20)],
  chooseSwaps [(0, 12), (0, 18), (0, 7)] [(0, 23), (0, 21), (0, 17)],
  chooseSwaps [(0, 21), (0, 12), (0, 22)] [(6, 7), (6, 19), (6, 23)],
  chooseSwaps [(0, 23), (0, 7), (0, 3)] [(1, 7), (1, 23), (1, 12)],
  chooseSwaps [(4, 8), (4, 14), (4, 9)] [(5, 10), (5, 11), (5, 9)],
  chooseSwaps [(2, 20), (5, 14)] [(4, 8), (11, 15)],
  chooseSwaps [(1, 5), (1, 8), (1, 3)] [(2, 11), (2, 3), (2, 5)]]

theorem refinedSplit24_coverage :
    binaryReachable refinedSplit24 255#24 = weightBitmap 24 8 := by decide +kernel

/-- Read backwards from the target, the last eleven switches act on two
independent groups of eight after relabeling wires. The next switch doubles
their 64 × 32 combinations. The four remaining switches cover every cut. -/
def refinedSplit16 : List (SwapOptions 16) := [
  chooseSwaps [(2, 3), (2, 15), (2, 8)] [(4, 7), (4, 12), (4, 10)],
  chooseSwaps [(4, 6), (4, 7), (4, 8)] [(9, 13), (9, 15), (9, 10)],
  chooseSwaps [(4, 6), (4, 5), (4, 15)] [(0, 10), (0, 11), (0, 2)],
  chooseSwaps [(0, 3), (0, 7), (0, 1)] [(6, 13), (6, 15), (6, 8)],
  chooseSwaps [(6, 8), (6, 15), (6, 13)] [(2, 9), (2, 14), (2, 11)],
  chooseSwaps [(0, 13), (0, 15), (0, 7)] [(0, 8), (0, 6), (0, 2)],
  chooseSwaps [(0, 15), (0, 2), (0, 10)] [(2, 6), (2, 8), (2, 7)],
  chooseSwaps [(3, 10), (3, 7), (3, 12)] [(2, 12), (2, 3), (2, 10)],
  chooseSwaps [(2, 13), (2, 12), (2, 6)] [(0, 8), (0, 2), (0, 15)],
  chooseSwaps [(2, 13), (2, 7), (2, 12)] [(0, 8), (0, 6), (0, 15)],
  chooseSwaps [(3, 11), (3, 4), (3, 10)] [(1, 4), (1, 14), (1, 11)],
  chooseSwaps [(3, 10), (3, 4), (3, 11)] [(1, 11), (1, 10), (1, 9)],
  chooseSwaps [(3, 14), (3, 11), (3, 5)] [(1, 3), (1, 9), (1, 10)],
  chooseSwaps [(1, 14), (1, 9), (1, 5)] [(3, 4), (3, 5), (3, 10)],
  chooseSwaps [(1, 5), (1, 14), (1, 9)] [(1, 11), (1, 3), (1, 14)],
  chooseSwaps [(4, 9), (4, 10), (4, 7)] [(1, 7), (1, 4), (1, 3)]]

theorem refinedSplit16_coverage :
    binaryReachable refinedSplit16 255#16 = weightBitmap 16 8 := by decide +kernel

/-- Flipping the final two choices complements the palette at the input.
Thus one splitter route can serve both palettes. -/
def refinedFinishFirst : List (SwapOptions 8) := [
  chooseSwaps [(1, 4), (1, 2), (1, 6)] [(1, 3), (1, 2), (1, 4)],
  chooseSwaps [(0, 1), (0, 7), (0, 6)] [(0, 3), (0, 4), (0, 7)],
  chooseSwaps [(1, 3), (1, 4), (1, 6)] [(2, 3), (2, 6), (2, 5)],
  chooseSwaps [(0, 1), (0, 4), (0, 3)] [(0, 6), (0, 1), (0, 7)],
  chooseSwaps [(1, 2), (1, 5), (1, 4)] [(1, 6), (1, 5), (1, 2)],
  chooseSwaps [(0, 3), (0, 1), (0, 6)] [(0, 3), (0, 6), (0, 7)],
  chooseSwaps [(1, 2), (1, 3), (1, 4)] [(1, 2), (1, 5), (1, 3)]]

def refinedFinishSecond : List (SwapOptions 8) :=
  chooseSwaps [(0, 5), (0, 1), (0, 3)] [(1, 3), (1, 6), (1, 2)] ::
  chooseSwaps [(0, 2), (0, 1), (0, 6)] [(2, 6), (2, 7), (2, 3)] ::
  chooseSwaps [(0, 5), (0, 6), (0, 4)] [(0, 2), (0, 5), (0, 3)] ::
  chooseSwaps [(1, 4), (1, 2), (1, 6)] [(0, 2), (0, 3), (0, 7)] ::
  chooseSwaps [(0, 3), (0, 1), (0, 5)] [(2, 6), (2, 4), (2, 5)] ::
  finishSecond.drop 5

def refinedFinishThird : List (SwapOptions 8) :=
  chooseSwaps [(0, 5), (0, 2), (0, 7)] [(1, 6), (1, 2), (1, 7)] ::
  chooseSwaps [(0, 4), (0, 7), (0, 5)] [(1, 7), (1, 3), (1, 4)] ::
  chooseSwaps [(2, 3), (2, 7), (2, 5)] [(0, 1), (0, 2), (0, 7)] ::
  chooseSwaps [(0, 6), (2, 5)] [(1, 3), (2, 6)] ::
  chooseSwaps [(0, 1), (0, 7), (0, 2)] [(0, 3), (0, 2), (0, 4)] ::
  finishThird.drop 5

def refinedFinish (g : Fin 3) : List (SwapOptions 8) :=
  if g = 0 then refinedFinishFirst else if g = 2 then refinedFinishThird else refinedFinishSecond

theorem refinedFinish_coverage (g : Fin 3) :
    binaryReachable (refinedFinish g) 15#8 = weightBitmap 8 4 := by
  revert g
  decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
