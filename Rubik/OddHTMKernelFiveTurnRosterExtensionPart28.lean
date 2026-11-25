module

public import Rubik.OddHTMKernelFiveTurnRosterExtensionCheck
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def fiveTurnExtensionRows28 : List (List (Fin 18) × Nat) := [
  ([0, 13, 8, 2], 0x0),
  ([0, 13, 8, 3], 0x77d3000077d7000000000000000000000000000000000000000000000000),
  ([0, 13, 8, 4], 0x485400004ce434f400006124000000000000000000000000000000000000),
  ([0, 13, 8, 5], 0x2f4400005a6c669400006634000000000000000000000000000000000000),
  ([0, 13, 8, 12], 0x8edc00008a5c1642000018b2),
  ([0, 13, 8, 13], 0x114c0000193c),
  ([0, 13, 8, 14], 0x2f7400007863407a0000273d),
  ([0, 13, 8, 15], 0x70f47896000077b4),
  ([0, 13, 8, 16], 0x3644000063a4000000000000000000000000000000000000),
  ([0, 13, 8, 17], 0x2d07000057cf),
  ([0, 13, 16, 6], 0x63c9000036f6000000000000000000000000000000000000),
  ([0, 13, 16, 7], 0x7b0b000073ef7b03000073e70000000000000000000000000e8500000e8d000000000000)
]

theorem fiveTurnExtensionRows28_checked : fiveTurnExtensionRows28.all checkFiveTurnExtensionRow = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
