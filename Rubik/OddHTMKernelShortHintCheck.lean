module

public import Rubik.OddHTMKernelShortRosterData
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def shortHint (data i : Nat) : Nat := (data >>> (10 * i)) % 1024

noncomputable def checkShortHintBlock (length start data : Nat) : Bool :=
  (List.finRange 128).all fun i =>
    if start + i.val < 18 ^ length then
      checkShortRosterWord shortCosetJobs (shortWordAt length (start + i.val)) (shortHint data i.val)
    else true

theorem checkShortHintBlock_sound {length start data i : Nat}
    (checked : checkShortHintBlock length start data = true) (small : i < 128)
    (address : start + i < 18 ^ length) :
    checkShortRosterWord shortCosetJobs (shortWordAt length (start + i)) (shortHint data i) = true := by
  have h := List.all_eq_true.mp checked (⟨i, small⟩ : Fin 128) (List.mem_finRange _)
  simpa only [if_pos address] using h

end Rubik.Cube.Odd.HTM
