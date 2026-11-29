module

public import Rubik.OddHTMKernelDepthFiveADMHPColumnCover
public import Rubik.OddHTMRoutedMDMLMLayer15
public import Rubik.OddHTMKernelDepthFiveADMHPSubgroupColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADMHPPrior : CosetColumnRows 27 := fun j c =>
  if depthFiveADMHPRadius j = 15 then ((mdmlmPhaseLayer15 c).1 ||| depthFiveADMHPSubgroupColumns15 c) else
  if depthFiveADMHPRadius j = 14 then ((mdmlmPhaseLayer14 c).1 ||| depthFiveADMHPSubgroupColumns14 c) else
  if depthFiveADMHPRadius j = 13 then (mdmlmPhaseLayer13 c).1 else
  (mdmlmPhaseLayer12 c).1

theorem depthFiveADMHPPrior_sound (j : Fin 27) (c : Fin 40320) :
    RawColumnSound (depthFiveADMHPRadius j) c (depthFiveADMHPPrior j c) := by
  rcases depthFiveADMHPRadius_cases j with radius | radius | radius | radius
  · simpa only [depthFiveADMHPPrior, radius, ite_true] using
      (RawColumnSound.or (mdmlmPhaseLayer15_sound c).1 (depthFiveADMHPSubgroupColumns15_sound c))
  · simpa only [depthFiveADMHPPrior, radius, ite_true, ite_false, show (14 : Nat) ≠ 15 by decide] using
      (RawColumnSound.or (mdmlmPhaseLayer14_sound c).1 (depthFiveADMHPSubgroupColumns14_sound c))
  · simpa only [depthFiveADMHPPrior, radius, ite_true, ite_false, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 14 by decide] using
      (mdmlmPhaseLayer13_sound c).1
  · simpa only [depthFiveADMHPPrior, radius, ite_false, show (12 : Nat) ≠ 15 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 13 by decide] using
      (mdmlmPhaseLayer12_sound c).1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
