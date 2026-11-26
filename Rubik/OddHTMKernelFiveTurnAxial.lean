module

public import Rubik.OddHTMKernelFourTurnAxial
public import Rubik.OddHTMKernelAxialRosterExtension
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart0
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart1
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart2
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart3
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart4
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart5
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart6
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart7
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart8
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart9
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart10
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart11
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart12
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart13
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart14
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart15
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart16
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart17
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart18
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart19
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart20
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart21
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart22
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart23
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart24
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart25
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart26
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart27
public import Rubik.OddHTMKernelFiveTurnAxialExtensionPart28
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

/-! The complete five-turn axial roster follows from the checked four-turn extensions. -/

def fiveTurnAxialExtensionRows : List (List (Fin 18) × Nat) :=
  fiveTurnAxialExtensionRows0 ++
  fiveTurnAxialExtensionRows1 ++
  fiveTurnAxialExtensionRows2 ++
  fiveTurnAxialExtensionRows3 ++
  fiveTurnAxialExtensionRows4 ++
  fiveTurnAxialExtensionRows5 ++
  fiveTurnAxialExtensionRows6 ++
  fiveTurnAxialExtensionRows7 ++
  fiveTurnAxialExtensionRows8 ++
  fiveTurnAxialExtensionRows9 ++
  fiveTurnAxialExtensionRows10 ++
  fiveTurnAxialExtensionRows11 ++
  fiveTurnAxialExtensionRows12 ++
  fiveTurnAxialExtensionRows13 ++
  fiveTurnAxialExtensionRows14 ++
  fiveTurnAxialExtensionRows15 ++
  fiveTurnAxialExtensionRows16 ++
  fiveTurnAxialExtensionRows17 ++
  fiveTurnAxialExtensionRows18 ++
  fiveTurnAxialExtensionRows19 ++
  fiveTurnAxialExtensionRows20 ++
  fiveTurnAxialExtensionRows21 ++
  fiveTurnAxialExtensionRows22 ++
  fiveTurnAxialExtensionRows23 ++
  fiveTurnAxialExtensionRows24 ++
  fiveTurnAxialExtensionRows25 ++
  fiveTurnAxialExtensionRows26 ++
  fiveTurnAxialExtensionRows27 ++
  fiveTurnAxialExtensionRows28

private theorem fiveTurnAxialExtensionWords : fiveTurnAxialExtensionRows.map Prod.fst = fourTurnAxialWords := by
  decide +kernel

private theorem fiveTurnAxialExtensions_checked : fiveTurnAxialExtensionRows.all
    checkFiveTurnAxialExtensionRow = true := by
  simp only [fiveTurnAxialExtensionRows, List.all_append, Bool.and_self,
    fiveTurnAxialExtensionRows0_checked, fiveTurnAxialExtensionRows1_checked, fiveTurnAxialExtensionRows2_checked,
    fiveTurnAxialExtensionRows3_checked, fiveTurnAxialExtensionRows4_checked, fiveTurnAxialExtensionRows5_checked,
    fiveTurnAxialExtensionRows6_checked, fiveTurnAxialExtensionRows7_checked, fiveTurnAxialExtensionRows8_checked,
    fiveTurnAxialExtensionRows9_checked, fiveTurnAxialExtensionRows10_checked, fiveTurnAxialExtensionRows11_checked,
    fiveTurnAxialExtensionRows12_checked, fiveTurnAxialExtensionRows13_checked, fiveTurnAxialExtensionRows14_checked,
    fiveTurnAxialExtensionRows15_checked, fiveTurnAxialExtensionRows16_checked, fiveTurnAxialExtensionRows17_checked,
    fiveTurnAxialExtensionRows18_checked, fiveTurnAxialExtensionRows19_checked, fiveTurnAxialExtensionRows20_checked,
    fiveTurnAxialExtensionRows21_checked, fiveTurnAxialExtensionRows22_checked, fiveTurnAxialExtensionRows23_checked,
    fiveTurnAxialExtensionRows24_checked, fiveTurnAxialExtensionRows25_checked, fiveTurnAxialExtensionRows26_checked,
    fiveTurnAxialExtensionRows27_checked, fiveTurnAxialExtensionRows28_checked]

theorem fiveTurnAxialWords_sound (w : List Turn) (length : w.length ≤ 5) :
    ∃ v ∈ fiveTurnAxialWords, ∃ s ∈ axialSymmetries,
      jobKey (v.map turnAt) = axialJobKey s (jobKey w).1 (jobKey w).2 := by
  apply axialRoster_of_one_turn_extensions (depth := 4) fourTurnAxialWords_sound ?_ ?_ w length
  · exact List.mem_map.mpr ⟨(0 : Fin 6022), List.mem_finRange _, by decide +kernel⟩
  · intro v member a
    rw [← fiveTurnAxialExtensionWords] at member
    obtain ⟨⟨word, raw⟩, used, rfl⟩ := List.mem_map.mp member
    have row := List.all_eq_true.mp fiveTurnAxialExtensions_checked (word, raw) used
    exact checkFiveTurnAxialExtensionAt_sound (List.all_eq_true.mp row a (List.mem_finRange a))

end Rubik.Cube.Odd.HTM.KernelCover
