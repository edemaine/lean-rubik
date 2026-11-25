module

public import Rubik.OddHTMKernelFiveTurnRosterExtensionCheck
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def fiveTurnExtensionRows12 : List (List (Fin 18) × Nat) := [
  ([0, 6, 16, 4], 0x4cc900004869000000000000000000000000000000000000000000000000000000000000),
  ([0, 6, 16, 5], 0x6feb00006fdf000000000000000000000000000000000000000000000000000000000000),
  ([0, 6, 16, 6], 0x0),
  ([0, 6, 16, 7], 0x0),
  ([0, 6, 16, 8], 0x0),
  ([0, 6, 16, 9], 0x0),
  ([0, 6, 16, 11], 0x0),
  ([0, 6, 17, 0], 0x41a600000000212f0000000023a6237621ca235221de00001ec600000000055f0000),
  ([0, 6, 17, 2], 0x165d26f518ed0000434f000060ba424804b636273bd4636700003ef90000000003160000),
  ([0, 6, 17, 3], 0x2f51000059b95aa959c9000059a9000066b55cb46bcb0000089f000000007c080000),
  ([0, 6, 17, 4], 0x6f90000089f3ef900001ec6),
  ([0, 6, 17, 5], 0x716b0000725f089f725f7bc24f084d2e00004b070000000006f90000000033260000),
  ([0, 6, 17, 6], 0x637700002b6a),
  ([0, 6, 17, 7], 0x73b700005cc43be4000021ba),
  ([0, 6, 17, 8], 0x0),
  ([0, 6, 17, 9], 0x0),
  ([0, 6, 17, 10], 0x231100003bf800000000000000000000000000000000000022f800003d81000000000000),
  ([0, 6, 17, 11], 0x2b5b00006342000000000000000000000000000000000000000000000000000000000000)
]

theorem fiveTurnExtensionRows12_checked : fiveTurnExtensionRows12.all checkFiveTurnExtensionRow = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
