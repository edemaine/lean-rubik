module

public import Rubik.Slotnet61Routing

/-! The splitters and eight-wire finishers of the lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Read backwards after relabeling wires so that each off branch is the identity.
Each of two twelve-wire blocks has four wires labeled by two-bit vectors and
eight by three-bit vectors. Three switches choose an orbit representative and
five XOR translations give its 32 images. These are exactly the four-wire
subsets meeting the first four wires in an odd number of places. The first
eight switches extend the product of these families to every eight-wire cut. -/
def refinedSplit24 : List (SwapOptions 24) := [
  chooseSwaps [(4, 12), (4, 17), (4, 8)] [(6, 14), (6, 21), (6, 13)],
  chooseSwaps [(2, 6), (2, 16), (2, 17)] [(5, 14), (5, 11), (5, 19)],
  chooseSwaps [(8, 10), (8, 21), (8, 11)] [(3, 19), (3, 17), (3, 4)],
  chooseSwaps [(1, 5), (1, 6), (1, 9)] [(11, 12), (11, 20), (11, 18)],
  chooseSwaps [(0, 10), (0, 6), (0, 9)] [(7, 23), (7, 19), (7, 21)],
  chooseSwaps [(1, 20), (1, 8), (1, 12)] [(3, 15), (3, 16), (3, 17)],
  chooseSwaps [(3, 7), (3, 22), (3, 4)] [(17, 23), (17, 21), (17, 18)],
  chooseSwaps [(6, 10), (6, 12), (6, 8)] [(13, 14), (13, 23), (13, 18)],
  chooseSwaps [(3, 20), (3, 18), (3, 10)] [(10, 20), (10, 23), (10, 18)],
  chooseSwaps [(0, 16), (17, 22)] [(1, 6), (13, 19)],
  chooseSwaps [(3, 18), (20, 23)] [(3, 20), (18, 23)],
  chooseSwaps [(0, 17), (1, 19)] [(6, 13), (16, 22)],
  chooseSwaps [(1, 17), (6, 22)] [(0, 19), (13, 16)],
  chooseSwaps [(1, 16), (1, 6), (1, 18)] [(0, 3), (0, 17), (0, 22)],
  chooseSwaps [(1, 16), (1, 23), (1, 6)] [(3, 17), (3, 18), (3, 20)],
  chooseSwaps [(3, 18), (3, 6), (3, 16)] [(0, 6), (0, 13), (0, 17)],
  chooseSwaps [(5, 11), (14, 21)] [(2, 4), (12, 15)],
  chooseSwaps [(4, 8), (4, 7), (4, 10)] [(4, 8), (4, 10), (4, 9)],
  chooseSwaps [(5, 12), (11, 15)] [(2, 14), (8, 21)],
  chooseSwaps [(5, 21), (11, 14)] [(2, 15), (8, 12)],
  chooseSwaps [(4, 10), (4, 8), (4, 7)] [(4, 8), (4, 7), (4, 9)],
  chooseSwaps [(9, 12), (14, 21)] [(2, 8), (10, 15)],
  chooseSwaps [(4, 11), (4, 12), (4, 9)] [(7, 14), (7, 21), (7, 10)],
  chooseSwaps [(4, 12), (4, 11), (4, 10)] [(2, 8), (2, 5), (2, 14)]]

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
