module

public import Rubik.OddHTMKernelShortHintCheck
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def shortHint3Block45 : Nat := 0x10000100300003000000000000000070000701000010000040002a0102a01004010040100406c0406c0f0100f01000010030000300000000000000000800008010000100c2a00c040a8040a82a0a82a0a82a5082a508b60a8b6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem shortHint3Block45_checked : checkShortHintBlock 3 5760 shortHint3Block45 = true := by
  decide +kernel


end Rubik.Cube.Odd.HTM
