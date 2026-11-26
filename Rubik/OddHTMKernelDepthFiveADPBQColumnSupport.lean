module

public import Rubik.OddHTMKernelDepthFiveADPBQColumnCover
public import Rubik.OddHTMRoutedMDMLMLayer15
public import Rubik.OddHTMKernelDepthFiveADMHQColumnSupport
public import Rubik.OddHTMKernelADPBQColumnReuse
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def depthFiveADPBQPrior : CosetColumnRows 121 := fun j c =>
  if depthFiveADPBQRadius j = 15 then (mdmlmPhaseLayer15 c).1 else
  if depthFiveADPBQRadius j = 14 then (mdmlmPhaseLayer14 c).1 else
  if depthFiveADPBQRadius j = 13 then (mdmlmPhaseLayer13 c).1 else
  (mdmlmPhaseLayer12 c).1

theorem depthFiveADPBQPrior_sound (j : Fin 121) (c : Fin 40320) :
    RawColumnSound (depthFiveADPBQRadius j) c (depthFiveADPBQPrior j c) := by
  rcases depthFiveADPBQRadius_cases j with radius | radius | radius | radius
  · simpa only [depthFiveADPBQPrior, radius, ite_true] using
      (mdmlmPhaseLayer15_sound c).1
  · simpa only [depthFiveADPBQPrior, radius, ite_true, ite_false, show (14 : Nat) ≠ 15 by decide] using
      (mdmlmPhaseLayer14_sound c).1
  · simpa only [depthFiveADPBQPrior, radius, ite_true, ite_false, show (13 : Nat) ≠ 15 by decide, show (13 : Nat) ≠ 14 by decide] using
      (mdmlmPhaseLayer13_sound c).1
  · simpa only [depthFiveADPBQPrior, radius, ite_false, show (12 : Nat) ≠ 15 by decide, show (12 : Nat) ≠ 14 by decide, show (12 : Nat) ≠ 13 by decide] using
      (mdmlmPhaseLayer12_sound c).1


theorem depthFiveADPBQPrior_fromADMHQ (i : Fin 110) (compatible : admhqToAdpbqCompatible i = true) :
    depthFiveADPBQPrior (admhqToAdpbqEntry i) = depthFiveADMHQPrior i := by
  obtain ⟨_, _, radius⟩ := admhqToAdpbqEntry_eq i compatible
  funext c
  simp only [depthFiveADPBQPrior, depthFiveADMHQPrior, radius]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
