module

public import Rubik.OddHTMKernelShallowRoster
import Mathlib.Tactic

/-! Replay extension hints with indexed rank data. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.KernelCover

open WordCertificate

/-- The positive code records a rank index and an axial symmetry. -/
def checkIndexedRosterHint {n : Nat} (rank : Fin n → Nat) (word : List (Fin 18)) (code : Nat) : Bool :=
  match code with
  | 0 => checkShallowRosterHint [] word 0
  | offset + 1 =>
    if available : offset / 16 < n then
      checkShallowRosterHint [rank ⟨offset / 16, available⟩] word (offset % 16 + 1)
    else false

theorem checkIndexedRosterHint_eq {n : Nat} (rank : Fin n → Nat) (word : List (Fin 18)) (code : Nat) :
    checkIndexedRosterHint rank word code = checkShallowRosterHint ((List.finRange n).map rank) word code := by
  cases code with
  | zero => rfl
  | succ offset =>
    by_cases available : offset / 16 < n
    · let i : Fin n := ⟨offset / 16, available⟩
      have bound : offset / 16 < ((List.finRange n).map rank).length := by simpa using available
      have getRank : ((List.finRange n).map rank)[offset / 16]? = some (rank i) := by
        rw [List.getElem?_eq_getElem bound, List.getElem_map, List.getElem_finRange]
        rfl
      have low : offset % 16 < 16 := Nat.mod_lt _ (by decide)
      simp only [checkIndexedRosterHint, dite_eq_left available, checkShallowRosterHint, getRank,
        Nat.mod_mod, Nat.div_eq_of_lt low, i]
      rfl
    · have tooLarge : ((List.finRange n).map rank).length ≤ offset / 16 := by
        simpa using Nat.le_of_not_gt available
      have missing : ((List.finRange n).map rank)[offset / 16]? = none :=
        List.getElem?_eq_none_iff.mpr tooLarge
      simp only [checkIndexedRosterHint, dite_eq_right available, checkShallowRosterHint, missing]

end Rubik.Cube.Odd.HTM.KernelCover
