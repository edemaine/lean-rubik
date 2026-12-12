module

public import Rubik.Slotnet61Routing

/-! The 16-wire splitter and eight-wire finishers of the lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def refinedSplit16 : List (SwapOptions 16) := [
  chooseSwaps [(3, 6), (3, 4), (3, 13)] [(2, 7), (2, 9), (2, 12)],
  chooseSwaps [(2, 8), (2, 13), (2, 4)] [(3, 12), (3, 11), (3, 4)],
  chooseSwaps [(2, 4), (2, 7), (2, 11)] [(0, 8), (0, 9), (0, 10)],
  chooseSwaps [(0, 1), (0, 2), (0, 8)] [(4, 11), (4, 10), (4, 13)],
  chooseSwaps [(0, 3), (0, 2), (0, 12)] [(3, 7), (3, 8), (3, 4)],
  chooseSwaps [(1, 13), (1, 10), (1, 9)] [(1, 9), (1, 11), (1, 8)],
  chooseSwaps [(2, 10), (2, 3), (2, 4)] [(2, 11), (2, 10), (2, 4)],
  chooseSwaps [(1, 7), (1, 4), (1, 2)] [(2, 7), (2, 9), (2, 4)],
  chooseSwaps [(7, 15), (7, 11), (7, 8)] [(4, 11), (4, 8), (4, 7)],
  chooseSwaps [(2, 9), (2, 8), (2, 5)] [(3, 9), (3, 8), (3, 6)],
  chooseSwaps [(0, 11), (0, 10), (0, 2)] [(0, 11), (0, 10), (0, 9)],
  chooseSwaps [(3, 14), (3, 8), (3, 11)] [(1, 11), (1, 3), (1, 14)],
  chooseSwaps [(8, 10), (8, 15), (8, 13)] [(1, 10), (1, 12), (1, 15)],
  chooseSwaps [(0, 3), (0, 4), (0, 8)] [(3, 7), (3, 4), (3, 11)],
  chooseSwaps [(4, 8), (4, 15), (4, 7)] [(7, 13), (7, 8), (7, 15)],
  chooseSwaps [(2, 15), (2, 6), (2, 5)] [(2, 15), (2, 5), (2, 9)]]

theorem refinedSplit16_coverage :
    binaryReachable refinedSplit16 255#16 = weightBitmap 16 8 := by decide +kernel

/-- Each finisher changes the first five switches and retains the last two
so the same split works for a palette and its complement. -/
def refinedFinishFirst : List (SwapOptions 8) :=
  chooseSwaps [(1, 2), (1, 4), (1, 5)] [(1, 3), (1, 2), (1, 6)] ::
  chooseSwaps [(0, 3), (0, 1), (0, 4)] [(1, 7), (1, 4), (1, 6)] ::
  chooseSwaps [(1, 2), (1, 4), (1, 3)] [(3, 5), (3, 4), (3, 6)] ::
  chooseSwaps [(0, 3), (0, 4), (0, 6)] [(0, 4), (0, 3), (0, 7)] ::
  chooseSwaps [(1, 3), (1, 2), (1, 6)] [(1, 6), (1, 2), (1, 5)] ::
  finishFirst.drop 5

def refinedFinishSecond : List (SwapOptions 8) :=
  chooseSwaps [(1, 5), (1, 4), (1, 2)] [(0, 6), (0, 1), (0, 3)] ::
  chooseSwaps [(0, 6), (0, 4), (0, 2)] [(1, 7), (1, 6), (1, 2)] ::
  chooseSwaps [(1, 4), (1, 2), (1, 3)] [(1, 5), (1, 6), (1, 2)] ::
  chooseSwaps [(0, 1), (0, 3), (0, 6)] [(1, 4), (1, 3), (1, 2)] ::
  chooseSwaps [(0, 3), (0, 6), (0, 1)] [(0, 6), (0, 3), (0, 5)] ::
  finishSecond.drop 5

def refinedFinishThird : List (SwapOptions 8) :=
  chooseSwaps [(1, 6), (1, 3), (1, 2)] [(0, 7), (0, 5), (0, 1)] ::
  chooseSwaps [(0, 1), (0, 3), (0, 4)] [(1, 4), (1, 5), (1, 7)] ::
  chooseSwaps [(0, 6), (0, 5), (0, 3)] [(1, 3), (1, 7), (1, 5)] ::
  chooseSwaps [(0, 1), (6, 7)] [(1, 7), (2, 5)] ::
  chooseSwaps [(0, 3), (0, 2), (0, 7)] [(1, 7), (1, 4), (1, 5)] ::
  finishThird.drop 5

def refinedFinish (g : Fin 3) : List (SwapOptions 8) :=
  if g = 0 then refinedFinishFirst else if g = 2 then refinedFinishThird else refinedFinishSecond

theorem refinedFinish_coverage (g : Fin 3) :
    binaryReachable (refinedFinish g) 15#8 = weightBitmap 8 4 := by
  revert g
  decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
