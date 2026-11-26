module

public import Rubik.OddHTMKernelAxialSelectionClosureChecked
public import Rubik.OddHTMKernelSixTurnExtensionData
import Mathlib.Tactic

/-! Check an empty orbit by a single lookup in the verified axial closure. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def checkClosedRosterHint {n : Nat} (rank : Fin n → Nat) (key : CoverKey × TwistKey) (code : Nat) : Bool :=
  if code = 0 then !orbitClosureSelected orbitClosureRow key.1 else checkFastKeyHint rank key code

theorem checkClosedRosterHint_sound {n : Nat} {rank : Fin n → Nat} {w : List (Fin 18)} {code : Nat}
    (checked : checkClosedRosterHint rank (recordedWordKey w) code = true) :
    checkIndexedRosterHint rank w code = true := by
  by_cases empty : code = 0
  · subst code
    have closed : orbitClosureSelected orbitClosureRow (recordedWordKey w).1 = false := by
      apply Bool.eq_false_iff.mpr
      intro selectedOrbit
      change (!orbitClosureSelected orbitClosureRow (recordedWordKey w).1) = true at checked
      rw [selectedOrbit] at checked
      cases checked
    apply List.all_eq_true.mpr
    intro axis _
    rw [selected_axial_false_of_savedOrbitClosure w closed]
    rfl
  · rw [← checkFastKeyHint_eq]
    simpa only [checkClosedRosterHint, ite_eq_right empty] using checked

def checkClosedSixTurnExtensionRow (base : Fin 6022) : Bool :=
  let phase := recordedPhase (fiveTurnAxialWord base)
  let data := sixTurnExtensionCodes base
  (List.finRange 18).all fun turn =>
    checkClosedRosterHint sixTurnRosterRank (recordedNextWordKey phase turn)
      ((data >>> (19 * turn.val)) &&& (2 ^ 19 - 1))

theorem checkClosedSixTurnExtensionRow_sound (base : Fin 6022)
    (checked : checkClosedSixTurnExtensionRow base = true) :
    checkSixTurnExtensionRowAll base = true := by
  apply List.all_eq_true.mpr
  intro turn member
  have valid := List.all_eq_true.mp checked turn member
  simp only [checkSixTurnExtensionAt, recordedNextWordKey_eq, checkFastKeyHint_eq]
  apply checkClosedRosterHint_sound
  simpa only [recordedNextWordKey_eq] using valid

theorem checkClosedSixTurnExtensionSlice_sound {size block : Nat}
    (checked : checkFinSlice checkClosedSixTurnExtensionRow size block = true) :
    checkFinSlice checkSixTurnExtensionRowAll size block = true := by
  apply List.all_eq_true.mpr
  intro off member
  have hint := List.all_eq_true.mp checked off member
  by_cases fits : size * block + off < 6022
  · simpa only [dite_eq_left fits] using
      checkClosedSixTurnExtensionRow_sound ⟨size * block + off, fits⟩ (by simpa only [dite_eq_left fits] using hint)
  · simp only [dite_eq_right fits]

end Rubik.Cube.Odd.HTM.KernelCover
