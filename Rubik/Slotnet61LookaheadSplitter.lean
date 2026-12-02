module

public import Rubik.Slotnet61Routing

/-! The 16-wire splitter used by the checked lookahead schedule. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def refinedSplit16 : List (SwapOptions 16) := [
  chooseSwaps [(3, 10), (3, 9), (3, 7)] [(0, 2), (0, 10), (0, 1)],
  chooseSwaps [(2, 3), (2, 11), (2, 9)] [(1, 7), (1, 10), (1, 3)],
  chooseSwaps [(0, 8), (0, 13), (0, 7)] [(1, 4), (1, 8), (1, 3)],
  chooseSwaps [(8, 13), (8, 9), (8, 10)] [(1, 11), (1, 10), (1, 9)],
  chooseSwaps [(0, 3), (0, 2), (0, 12)] [(3, 7), (3, 8), (3, 4)],
  chooseSwaps [(1, 13), (1, 10), (1, 9)] [(1, 9), (1, 11), (1, 8)],
  chooseSwaps [(2, 10), (2, 3), (2, 4)] [(2, 11), (2, 10), (2, 4)],
  chooseSwaps [(1, 7), (1, 4), (1, 2)] [(2, 7), (2, 9), (2, 4)],
  chooseSwaps [(7, 15), (7, 11), (7, 8)] [(4, 11), (4, 8), (4, 7)],
  chooseSwaps [(2, 9), (2, 8), (2, 5)] [(3, 9), (3, 8), (3, 6)],
  chooseSwaps [(0, 11), (0, 10), (0, 2)] [(0, 11), (0, 10), (0, 9)],
  chooseSwaps [(3, 14), (3, 8), (3, 11)] [(1, 11), (1, 3), (1, 14)],
  chooseSwaps [(8, 10), (8, 15), (8, 13)] [(1, 10), (1, 13), (1, 12)],
  chooseSwaps [(0, 3), (0, 4), (0, 8)] [(3, 7), (3, 4), (3, 11)],
  chooseSwaps [(1, 7), (1, 4), (1, 8)] [(1, 7), (1, 13), (1, 8)],
  chooseSwaps [(2, 15), (2, 5), (2, 3)] [(2, 15), (2, 5), (2, 9)]]

theorem refinedSplit16_coverage :
    binaryReachable refinedSplit16 255#16 = weightBitmap 16 8 := by decide +kernel

end Rubik.Cube.Slotnet61.Lookahead
