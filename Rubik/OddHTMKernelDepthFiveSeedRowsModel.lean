module

public import Rubik.OddHTMKernelDepthFiveMDMLMEntries
public import Rubik.OddHTMKernelDepthFiveAPCQIEntries
public import Rubik.OddHTMRoutedPhase18Cover
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-! Entry shifts and subgroup rows can be reused across the APCQI family. -/

private theorem depthFiveAPCQIEntry_same_length (i : Fin 5) (j : Fin 13) :
    (depthFiveAPCQIEntry i j).moves.length = (depthFiveAPCQIEntry 0 j).moves.length := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem depthFiveAPCQI_seed_check_eq (i : Fin 5) (c : Fin 40320) (row : CosetRowSource 13 24) :
    row.check (depthFiveAPCQIEntry i) phase18Seed 20 c =
      row.check (depthFiveAPCQIEntry 0) phase18Seed 20 c := by
  simp only [CosetRowSource.check, depthFiveAPCQIEntry_same_length]
  rfl

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
