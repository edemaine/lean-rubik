module

public import Rubik.Slotnet61Routing

/-! The 16-wire splitter and eight-wire finishers of the lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def refinedSplit16 : List (SwapOptions 16) := [
  chooseSwaps [(1, 9), (1, 7), (1, 3)] [(1, 8), (1, 2), (1, 12)],
  chooseSwaps [(5, 8), (5, 11), (5, 10)] [(0, 2), (0, 3), (0, 4)],
  chooseSwaps [(3, 4), (3, 7), (3, 6)] [(1, 11), (1, 12), (1, 2)],
  chooseSwaps [(1, 4), (1, 11), (1, 3)] [(8, 9), (8, 13), (8, 10)],
  chooseSwaps [(0, 6), (0, 4), (0, 12)] [(0, 2), (0, 7), (0, 3)],
  chooseSwaps [(1, 13), (1, 10), (1, 9)] [(1, 9), (1, 11), (1, 8)],
  chooseSwaps [(2, 10), (2, 3), (2, 4)] [(2, 11), (2, 10), (2, 4)],
  chooseSwaps [(1, 7), (1, 4), (1, 2)] [(2, 7), (2, 9), (2, 4)],
  chooseSwaps [(7, 15), (7, 11), (7, 8)] [(4, 11), (4, 8), (4, 7)],
  chooseSwaps [(2, 9), (2, 8), (2, 5)] [(3, 9), (3, 8), (3, 6)],
  chooseSwaps [(0, 11), (0, 10), (0, 2)] [(0, 11), (0, 10), (0, 9)],
  chooseSwaps [(3, 14), (3, 8), (3, 11)] [(1, 11), (1, 3), (1, 14)],
  chooseSwaps [(8, 13), (8, 15), (8, 10)] [(0, 1), (0, 10), (0, 12)],
  chooseSwaps [(3, 11), (3, 7), (3, 8)] [(2, 11), (2, 4), (2, 7)],
  chooseSwaps [(4, 11), (4, 12), (4, 8)] [(7, 13), (7, 8), (7, 15)],
  chooseSwaps [(2, 15), (2, 4), (2, 3)] [(2, 15), (2, 5), (2, 9)]]

theorem refinedSplit16_coverage :
    binaryReachable refinedSplit16 255#16 = weightBitmap 16 8 := by decide +kernel

/-- Flipping the final two choices complements the palette at the input.
Thus one splitter route can serve both palettes. -/
def refinedFinishFirst : List (SwapOptions 8) := [
  chooseSwaps [(2, 3), (2, 5), (2, 6)] [(2, 5), (2, 6), (2, 4)],
  chooseSwaps [(0, 1), (0, 3), (0, 4)] [(0, 3), (0, 6), (0, 7)],
  chooseSwaps [(1, 4), (1, 3), (1, 2)] [(2, 3), (2, 6), (2, 4)],
  chooseSwaps [(0, 6), (0, 3), (0, 1)] [(0, 3), (0, 7), (0, 4)],
  chooseSwaps [(1, 6), (1, 5), (1, 3)] [(3, 5), (3, 4), (3, 6)],
  chooseSwaps [(0, 3), (0, 6), (0, 1)] [(0, 3), (0, 1), (0, 7)],
  chooseSwaps [(1, 2), (1, 3), (1, 4)] [(1, 2), (1, 5), (1, 3)]]

def refinedFinishSecond : List (SwapOptions 8) :=
  chooseSwaps [(0, 3), (0, 1), (0, 5)] [(0, 6), (0, 4), (0, 5)] ::
  chooseSwaps [(0, 1), (0, 3), (0, 7)] [(0, 6), (0, 1), (0, 4)] ::
  chooseSwaps [(0, 5), (0, 2), (0, 3)] [(0, 6), (0, 3), (0, 4)] ::
  chooseSwaps [(0, 3), (0, 4), (0, 6)] [(1, 2), (1, 7), (1, 3)] ::
  chooseSwaps [(0, 2), (0, 4), (0, 3)] [(1, 5), (1, 2), (1, 6)] ::
  finishSecond.drop 5

def refinedFinishThird : List (SwapOptions 8) :=
  chooseSwaps [(2, 5), (2, 6), (2, 3)] [(0, 7), (0, 6), (0, 1)] ::
  chooseSwaps [(1, 3), (1, 4), (1, 5)] [(2, 4), (2, 7), (2, 5)] ::
  chooseSwaps [(0, 3), (0, 7), (0, 1)] [(1, 5), (1, 7), (1, 2)] ::
  chooseSwaps [(0, 7), (3, 5)] [(1, 7), (2, 5)] ::
  chooseSwaps [(0, 3), (0, 4), (0, 2)] [(1, 2), (1, 4), (1, 3)] ::
  finishThird.drop 5

def refinedFinish (g : Fin 3) : List (SwapOptions 8) :=
  if g = 0 then refinedFinishFirst else if g = 2 then refinedFinishThird else refinedFinishSecond

theorem refinedFinish_coverage (g : Fin 3) :
    binaryReachable (refinedFinish g) 15#8 = weightBitmap 8 4 := by
  revert g
  decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
