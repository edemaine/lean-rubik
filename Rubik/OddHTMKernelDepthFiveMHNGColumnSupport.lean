module

public import Rubik.OddHTMKernelDepthFiveMHNGColumnCover
public import Rubik.OddHTMRoutedMDMLMLayer15
public import Rubik.OddHTMKernelDepthFiveMHNGSubgroupColumns
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem depthFiveMHNGRadius_cases (j : Fin 46) :
    depthFiveMHNGRadius j = 15 ∨ depthFiveMHNGRadius j = 14 ∨
    depthFiveMHNGRadius j = 13 ∨ depthFiveMHNGRadius j = 12 := by
  fin_cases j <;> decide +kernel

def depthFiveMHNGPrior : CosetColumnRows 46 := fun j c =>
  if depthFiveMHNGRadius j = 15 then (mdmlmPhaseLayer15 c).1 ||| depthFiveMHNGSubgroupColumns15 c else
  if depthFiveMHNGRadius j = 14 then (mdmlmPhaseLayer14 c).1 ||| depthFiveMHNGSubgroupColumns14 c else
  if depthFiveMHNGRadius j = 13 then (mdmlmPhaseLayer13 c).1 ||| depthFiveMHNGSubgroupColumns13 c else
  (mdmlmPhaseLayer12 c).1

theorem depthFiveMHNGPrior_sound (j : Fin 46) (c : Fin 40320) :
    RawColumnSound (depthFiveMHNGRadius j) c (depthFiveMHNGPrior j c) := by
  rcases depthFiveMHNGRadius_cases j with hr | hr | hr | hr
  · simpa only [depthFiveMHNGPrior, hr, ite_true] using
      (RawColumnSound.or (mdmlmPhaseLayer15_sound c).1 (depthFiveMHNGSubgroupColumns15_sound c))
  · simpa only [depthFiveMHNGPrior, hr, ite_false, show (14 : Nat) ≠ 15 by decide, ite_true] using
      (RawColumnSound.or (mdmlmPhaseLayer14_sound c).1 (depthFiveMHNGSubgroupColumns14_sound c))
  · simpa only [depthFiveMHNGPrior, hr, ite_false, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 14 by decide, ite_true] using
      (RawColumnSound.or (mdmlmPhaseLayer13_sound c).1 (depthFiveMHNGSubgroupColumns13_sound c))
  · simpa only [depthFiveMHNGPrior, hr, ite_false, show (12 : Nat) ≠ 15 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 13 by decide] using
      (mdmlmPhaseLayer12_sound c).1

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
