module

public import Rubik.Slotnet61Routing

/-! The splitters and eight-wire finishers of the lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Split eight of the 24 wires off for the first pair of colors. -/
def refinedSplit24 : List (SwapOptions 24) := [
  chooseSwaps [(3, 8), (3, 4), (3, 17)] [(2, 14), (2, 18), (2, 12)],
  chooseSwaps [(2, 16), (2, 21), (2, 11)] [(5, 18), (5, 23), (5, 6)],
  chooseSwaps [(0, 1), (0, 16), (0, 3)] [(11, 12), (11, 13), (11, 14)],
  chooseSwaps [(8, 13), (8, 22), (8, 11)] [(3, 4), (3, 23), (3, 21)],
  chooseSwaps [(8, 12), (8, 19), (8, 17)] [(14, 21), (14, 20), (14, 16)],
  chooseSwaps [(1, 11), (1, 20), (1, 2)] [(5, 21), (5, 15), (5, 8)],
  chooseSwaps [(4, 10), (4, 21), (4, 22)] [(8, 18), (8, 17), (8, 9)],
  chooseSwaps [(1, 6), (1, 8), (1, 13)] [(3, 9), (3, 7), (3, 11)],
  chooseSwaps [(6, 8), (6, 19), (6, 15)] [(4, 10), (4, 14), (4, 18)],
  chooseSwaps [(7, 16), (7, 23), (7, 12)] [(8, 18), (8, 9), (8, 11)],
  chooseSwaps [(11, 21), (11, 12), (11, 16)] [(2, 14), (2, 6), (2, 15)],
  chooseSwaps [(1, 21), (1, 16), (1, 20)] [(5, 11), (5, 19), (5, 23)],
  chooseSwaps [(1, 8), (1, 23), (1, 2)] [(4, 21), (4, 20), (4, 11)],
  chooseSwaps [(6, 8), (6, 18), (6, 9)] [(2, 17), (2, 3), (2, 8)],
  chooseSwaps [(4, 23), (4, 7), (4, 19)] [(6, 10), (6, 12), (6, 18)],
  chooseSwaps [(0, 11), (0, 1), (0, 8)] [(12, 13), (12, 17), (12, 19)],
  chooseSwaps [(4, 12), (4, 22), (4, 18)] [(0, 18), (0, 23), (0, 13)],
  chooseSwaps [(0, 3), (0, 17), (0, 10)] [(0, 19), (0, 11), (0, 14)],
  chooseSwaps [(3, 12), (3, 5), (3, 17)] [(4, 5), (4, 18), (4, 16)],
  chooseSwaps [(1, 15), (1, 8), (1, 14)] [(1, 2), (1, 3), (1, 9)],
  chooseSwaps [(0, 22), (0, 7), (0, 8)] [(0, 14), (0, 7), (0, 16)],
  chooseSwaps [(0, 22), (0, 18), (0, 4)] [(7, 12), (7, 11), (7, 10)],
  chooseSwaps [(3, 22), (3, 13), (3, 21)] [(8, 22), (8, 17), (8, 13)],
  chooseSwaps [(1, 21), (1, 8), (1, 19)] [(6, 12), (6, 17), (6, 10)]]

theorem refinedSplit24_coverage :
    binaryReachable refinedSplit24 255#24 = weightBitmap 24 8 := by decide +kernel

/-- Read backwards from the target, the last eleven switches act on two
independent groups of eight after relabeling wires. The next switch doubles
their 64 × 32 combinations. The four remaining switches cover every cut. -/
def refinedSplit16 : List (SwapOptions 16) := [
  chooseSwaps [(0, 4), (0, 6), (0, 1)] [(2, 13), (2, 9), (2, 8)],
  chooseSwaps [(0, 10), (0, 11), (0, 6)] [(1, 9), (1, 15), (1, 4)],
  chooseSwaps [(6, 13), (6, 11), (6, 7)] [(0, 2), (0, 8), (0, 12)],
  chooseSwaps [(4, 10), (4, 9), (4, 8)] [(3, 15), (3, 11), (3, 6)],
  chooseSwaps [(0, 4), (0, 9), (0, 8)] [(1, 2), (1, 7), (1, 13)],
  chooseSwaps [(6, 10), (6, 9), (6, 8)] [(0, 6), (0, 15), (0, 4)],
  chooseSwaps [(6, 8), (6, 7), (6, 9)] [(4, 15), (4, 7), (4, 9)],
  chooseSwaps [(4, 10), (4, 6), (4, 7)] [(0, 8), (0, 4), (0, 15)],
  chooseSwaps [(4, 6), (4, 7), (4, 10)] [(0, 6), (0, 8), (0, 4)],
  chooseSwaps [(0, 13), (0, 7), (0, 10)] [(4, 8), (4, 6), (4, 15)],
  chooseSwaps [(2, 12), (2, 9), (2, 11)] [(1, 3), (1, 9), (1, 2)],
  chooseSwaps [(2, 9), (2, 14), (2, 11)] [(1, 2), (1, 3), (1, 11)],
  chooseSwaps [(2, 14), (2, 3), (2, 9)] [(1, 11), (1, 2), (1, 9)],
  chooseSwaps [(2, 3), (2, 5), (2, 14)] [(1, 14), (1, 5), (1, 3)],
  chooseSwaps [(1, 12), (1, 3), (1, 2)] [(2, 11), (2, 3), (2, 9)],
  chooseSwaps [(2, 14), (2, 5), (2, 3)] [(1, 2), (1, 5), (1, 9)]]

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
  chooseSwaps [(1, 2), (1, 5), (1, 6)] [(0, 1), (0, 2), (0, 4)] ::
  chooseSwaps [(0, 6), (0, 1), (0, 7)] [(3, 4), (3, 6), (3, 7)] ::
  chooseSwaps [(1, 4), (1, 6), (1, 5)] [(2, 4), (2, 5), (2, 3)] ::
  chooseSwaps [(0, 7), (0, 4), (0, 2)] [(1, 6), (1, 3), (1, 7)] ::
  chooseSwaps [(0, 3), (0, 1), (0, 5)] [(2, 6), (2, 4), (2, 5)] ::
  finishSecond.drop 5

def refinedFinishThird : List (SwapOptions 8) :=
  chooseSwaps [(1, 7), (1, 5), (1, 6)] [(0, 7), (0, 6), (0, 5)] ::
  chooseSwaps [(1, 4), (1, 5), (1, 7)] [(2, 3), (2, 4), (2, 7)] ::
  chooseSwaps [(0, 3), (0, 7), (0, 1)] [(0, 7), (0, 2), (0, 5)] ::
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
