module

public import Rubik.OddHTMKernelFiveTurnRosterExtensionCheck
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def fiveTurnExtensionRows4 : List (List (Fin 18) × Nat) := [
  ([0, 6, 0, 14], 0x106000000fe0000000000000000000000005b78000030585b8f0000306f),
  ([0, 6, 0, 15], 0xfe0000010100000000000000000000000000000000000086a10000869e35ee000035d1),
  ([0, 6, 0, 17], 0x101000000fe0000000000000000000000000000000000004d0e00004d1151c9000051d6),
  ([0, 6, 1, 3], 0x6c480000677881b8000081b8000000000000000000000000000000000000000000000000),
  ([0, 6, 1, 4], 0xbe000001de),
  ([0, 6, 1, 5], 0x6c280000676881c8000081d8000000000000000000000000000000000000000000000000),
  ([0, 6, 1, 6], 0x0),
  ([0, 6, 1, 7], 0x0),
  ([0, 6, 1, 8], 0x1c200001152),
  ([0, 6, 1, 9], 0x113e0000190e),
  ([0, 6, 1, 10], 0x116e00001a3e),
  ([0, 6, 1, 11], 0x118e00001a4e),
  ([0, 6, 1, 12], 0x90400000868260e9000065b2),
  ([0, 6, 1, 13], 0x0),
  ([0, 6, 1, 14], 0x8460000033f729b800002be0),
  ([0, 6, 1, 15], 0x8eee00008a4e1631000018a1),
  ([0, 6, 1, 16], 0x659e0000396e000000000000000000000000),
  ([0, 6, 1, 17], 0x2f860000787840690000271f)
]

theorem fiveTurnExtensionRows4_checked : fiveTurnExtensionRows4.all checkFiveTurnExtensionRow = true := by
  decide +kernel

end Rubik.Cube.Odd.HTM.KernelCover
