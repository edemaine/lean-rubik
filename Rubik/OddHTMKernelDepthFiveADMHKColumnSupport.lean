module

public import Rubik.OddHTMKernelDepthFiveADMHKColumnCover
public import Rubik.OddHTMRoutedMDMLMLayer15
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHKPrior : CosetColumnRows 56 := fun j c =>
  if depthFiveADMHKRadius j = 15 then (mdmlmPhaseLayer15 c).1 else (mdmlmPhaseLayer14 c).1

theorem depthFiveADMHKPrior_sound (j : Fin 56) (c : Fin 40320) :
    RawColumnSound (depthFiveADMHKRadius j) c (depthFiveADMHKPrior j c) := by
  rcases depthFiveADMHKRadius_cases j with radius | radius
  · simpa only [depthFiveADMHKPrior, radius, ite_true] using (mdmlmPhaseLayer15_sound c).1
  · simpa only [depthFiveADMHKPrior, radius, show (14 : Nat) ≠ 15 by decide, ite_false] using
      (mdmlmPhaseLayer14_sound c).1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
