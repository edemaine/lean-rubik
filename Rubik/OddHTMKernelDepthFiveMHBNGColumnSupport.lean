module

public import Rubik.OddHTMKernelDepthFiveMHBNGColumnCover
public import Rubik.OddHTMRoutedMDMLMLayer15
public import Rubik.OddHTMKernelDepthFiveMHBNGSubgroupColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveMHBNGPrior : CosetColumnRows 42 := fun j c =>
  if depthFiveMHBNGRadius j = 15 then ((mdmlmPhaseLayer15 c).1 ||| depthFiveMHBNGSubgroupColumns15 c) else
  if depthFiveMHBNGRadius j = 14 then ((mdmlmPhaseLayer14 c).1 ||| depthFiveMHBNGSubgroupColumns14 c) else
  if depthFiveMHBNGRadius j = 13 then (mdmlmPhaseLayer13 c).1 else
  (mdmlmPhaseLayer12 c).1

theorem depthFiveMHBNGPrior_sound (j : Fin 42) (c : Fin 40320) :
    RawColumnSound (depthFiveMHBNGRadius j) c (depthFiveMHBNGPrior j c) := by
  rcases depthFiveMHBNGRadius_cases j with radius | radius | radius | radius
  · simpa only [depthFiveMHBNGPrior, radius, ite_true] using
      (RawColumnSound.or (mdmlmPhaseLayer15_sound c).1 (depthFiveMHBNGSubgroupColumns15_sound c))
  · simpa only [depthFiveMHBNGPrior, radius, ite_true, ite_false, show (14 : Nat) ≠ 15 by decide] using
      (RawColumnSound.or (mdmlmPhaseLayer14_sound c).1 (depthFiveMHBNGSubgroupColumns14_sound c))
  · simpa only [depthFiveMHBNGPrior, radius, ite_true, ite_false, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 14 by decide] using
      (mdmlmPhaseLayer13_sound c).1
  · simpa only [depthFiveMHBNGPrior, radius, ite_false, show (12 : Nat) ≠ 15 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 13 by decide] using
      (mdmlmPhaseLayer12_sound c).1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
