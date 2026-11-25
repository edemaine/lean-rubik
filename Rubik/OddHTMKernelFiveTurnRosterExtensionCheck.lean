module

public import Rubik.OddHTMKernelFiveTurnRosterData
public import Rubik.OddHTMKernelShallowRoster
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

def fiveTurnExtensionHint (row : Nat) (i : Fin 18) : Nat :=
  (row >>> (16 * i.val)) % 65536

def checkFiveTurnExtensionRow (row : List (Fin 18) × Nat) : Bool :=
  (List.finRange 18).all fun i =>
    checkShallowRosterHint fiveTurnRosterRanks (row.1 ++ [i]) (fiveTurnExtensionHint row.2 i)

end Rubik.Cube.Odd.HTM.KernelCover
