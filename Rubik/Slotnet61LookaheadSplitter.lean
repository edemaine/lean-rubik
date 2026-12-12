module

public import Rubik.Slotnet61Routing

/-! The splitters and eight-wire finishers of the lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Read backwards, relabeling wires so the off branch is the identity.
The last 16 switches select four wires from each of two groups of twelve.
Each group realizes 256 distinct choices, so all 2¹⁶ settings give different
cuts. The first eight switches extend these to all eight-element subsets. -/
def refinedSplit24 : List (SwapOptions 24) := [
  chooseSwaps [(5, 8), (5, 20), (5, 17)] [(4, 9), (4, 23), (4, 10)],
  chooseSwaps [(6, 8), (6, 12), (6, 18)] [(1, 21), (1, 14), (1, 19)],
  chooseSwaps [(4, 16), (4, 8), (4, 6)] [(2, 17), (2, 15), (2, 19)],
  chooseSwaps [(4, 13), (4, 23), (4, 10)] [(7, 12), (7, 22), (7, 11)],
  chooseSwaps [(3, 21), (3, 4), (3, 23)] [(1, 2), (1, 10), (1, 20)],
  chooseSwaps [(6, 22), (6, 18), (6, 17)] [(7, 13), (7, 11), (7, 9)],
  chooseSwaps [(3, 15), (3, 16), (3, 9)] [(14, 18), (14, 21), (14, 20)],
  chooseSwaps [(8, 22), (8, 14), (8, 12)] [(1, 16), (1, 7), (1, 10)],
  chooseSwaps [(0, 21), (0, 3), (0, 19)] [(1, 13), (1, 22), (1, 16)],
  chooseSwaps [(1, 21), (1, 22), (1, 19)] [(6, 23), (6, 7), (6, 18)],
  chooseSwaps [(1, 23), (1, 21), (1, 19)] [(18, 21), (18, 22), (18, 23)],
  chooseSwaps [(1, 6), (1, 19), (1, 23)] [(1, 21), (1, 22), (1, 7)],
  chooseSwaps [(1, 7), (1, 23), (1, 6)] [(18, 21), (18, 22), (18, 19)],
  chooseSwaps [(1, 6), (1, 7), (1, 19)] [(1, 19), (1, 18), (1, 23)],
  chooseSwaps [(0, 3), (0, 16), (0, 13)] [(0, 13), (0, 16), (0, 3)],
  chooseSwaps [(0, 17), (0, 3), (0, 16)] [(0, 16), (0, 17), (0, 3)],
  chooseSwaps [(4, 15), (4, 9), (4, 14)] [(3, 10), (3, 12), (3, 5)],
  chooseSwaps [(3, 15), (3, 12), (3, 14)] [(2, 8), (2, 20), (2, 11)],
  chooseSwaps [(3, 20), (3, 15), (3, 14)] [(2, 15), (2, 12), (2, 20)],
  chooseSwaps [(3, 8), (3, 14), (3, 20)] [(3, 15), (3, 12), (3, 11)],
  chooseSwaps [(3, 11), (3, 20), (3, 8)] [(2, 15), (2, 12), (2, 14)],
  chooseSwaps [(2, 14), (2, 3), (2, 8)] [(2, 20), (2, 3), (2, 11)],
  chooseSwaps [(4, 9), (4, 5), (4, 10)] [(4, 10), (4, 5), (4, 9)],
  chooseSwaps [(4, 9), (4, 8), (4, 5)] [(4, 8), (4, 5), (4, 9)]]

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
  chooseSwaps [(0, 12), (0, 6), (0, 2)] [(0, 7), (0, 8), (0, 15)],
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
