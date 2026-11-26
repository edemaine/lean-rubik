module

public import Rubik.OddHTMKernelDepthFiveMBKBMColumnCover
public import Rubik.OddHTMRoutedMDMLMLayer15
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMBKBMPrior : CosetColumnRows 36 := fun j c =>
  if depthFiveMBKBMRadius j = 15 then (mdmlmPhaseLayer15 c).1 else
  if depthFiveMBKBMRadius j = 14 then (mdmlmPhaseLayer14 c).1 else
  if depthFiveMBKBMRadius j = 13 then (mdmlmPhaseLayer13 c).1 else
  (mdmlmPhaseLayer12 c).1

theorem depthFiveMBKBMPrior_sound (j : Fin 36) (c : Fin 40320) :
    RawColumnSound (depthFiveMBKBMRadius j) c (depthFiveMBKBMPrior j c) := by
  rcases depthFiveMBKBMRadius_cases j with radius | radius | radius | radius
  · simpa only [depthFiveMBKBMPrior, radius, ite_true] using
      (mdmlmPhaseLayer15_sound c).1
  · simpa only [depthFiveMBKBMPrior, radius, ite_true, ite_false, show (14 : Nat) ≠ 15 by decide] using
      (mdmlmPhaseLayer14_sound c).1
  · simpa only [depthFiveMBKBMPrior, radius, ite_true, ite_false, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 14 by decide] using
      (mdmlmPhaseLayer13_sound c).1
  · simpa only [depthFiveMBKBMPrior, radius, ite_false, show (12 : Nat) ≠ 15 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 13 by decide] using
      (mdmlmPhaseLayer12_sound c).1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
