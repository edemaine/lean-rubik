module

public import Rubik.OneTurnStage
public import Rubik.SlotnetRowRandomization
public import Rubik.SliceWordReduce
import Rubik.CenterOrbit
import Mathlib.Tactic

/-! These row words agree with the plain column turn on the selected orbit
and commute with that turn on the whole reference cube. -/

@[expose] public section

namespace Rubik.Cube.SlotnetColumnFrame

open SlotnetRowRandomization

def column (side : Bool) (angle : Angle) : Move 2 := (.z, (2, side), angle)

def frontClockwise : List (Move 2) :=
  (parseReferenceWord
    "R 2F' R' D 2F D' L 2F L' 2F' U 2F U' 2F L 2F' L' D 2F' D' R 2F R'").getD []

def backClockwise : List (Move 2) :=
  (parseReferenceWord
    "L 2B' L' D 2B D' R 2B R' 2B' U 2B U' 2B R 2B' R' D 2B' D' L 2B L'").getD []

/-- A row-only word realizing the selected action of the given column turn. -/
def frameWord : Bool → Angle → List (Move 2)
  | true, .positive => undo inverse frontClockwise
  | true, .negative => frontClockwise
  | true, .half => frontClockwise ++ frontClockwise
  | false, .positive => backClockwise
  | false, .negative => undo inverse backClockwise
  | false, .half => backClockwise ++ backClockwise

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem frameWord_rows_only (side : Bool) (angle : Angle) :
    ∀ t ∈ frameWord side angle, t.2.1.1 ≠ 2 := by
  cases side <;> cases angle <;> decide +kernel

theorem frameWord_selected (side : Bool) (angle : Angle) (i : Fin 24) :
    rowAction (frameWord side angle) (speffz 2 1 i) =
      permutation (column side angle) (speffz 2 1 i) := by
  have h : ∀ j : Fin 24, (rowAction (frameWord side angle) (speffz 2 1 j)).val =
      (permutation (column side angle) (speffz 2 1 j)).val := by
    cases side <;> cases angle <;> decide +kernel
  exact Subtype.ext (h i)

private theorem eval_eq_one_of_card_zero (word : List (Move 2))
    (h : (moved word).card = 0) : eval permutation word = 1 := by
  apply Equiv.ext
  intro s
  by_contra he
  have hm := (mem_moved _ s).mpr he
  rw [Finset.card_eq_zero.mp h] at hm
  exact Finset.notMem_empty _ hm

theorem frameWord_outer_idle (side : Bool) (angle : Angle) :
    outerAction (frameWord side angle) = 1 := by
  apply eval_eq_one_of_card_zero
  cases side <;> cases angle <;> decide +kernel

/-- The frame can be inserted into both row choices without affecting
the plain column action outside the selected orbit. -/
theorem frameWord_commutes (side : Bool) (angle : Angle) :
    Commute (rowAction (frameWord side angle)) (permutation (column side angle)) := by
  let row := batchWord (m := 2) [1] [] (frameWord side angle)
  let col := column side angle
  have hcheck : (moved (row ++ [col] ++ undo inverse row ++ [inverse col])).card = 0 := by
    cases side <;> cases angle <;> decide +kernel
  have h := eval_eq_one_of_card_zero _ hcheck
  let R := rowAction (frameWord side angle)
  let V := permutation col
  simp only [eval_append, eval_singleton, eval_undo _ _ inverse_perm, inverse_perm] at h
  change V⁻¹ * (R⁻¹ * (V * R)) = 1 at h
  change R * V = V * R
  calc
    R * V = (R * V) * (V⁻¹ * (R⁻¹ * (V * R))) := by rw [h, mul_one]
    _ = V * R := by group

theorem column_pow_four (side : Bool) (angle : Angle) :
    permutation (column side angle) ^ 4 = 1 := by
  let q := quarter (m := 2) .z (2, side)
  have hq : q ^ 4 = 1 := quarter_pow_four _ _
  cases angle with
  | positive => exact hq
  | half =>
    change (q * q) ^ 4 = 1
    rw [show q * q = q ^ 2 by rw [pow_two], ← pow_mul,
      show 2 * 4 = 4 * 2 by decide, pow_mul, hq, one_pow]
  | negative =>
    change (q⁻¹) ^ 4 = 1
    rw [inv_pow, hq, inv_one]

private theorem pow_mod_four {G : Type*} [Group G] (V : G) (hV : V ^ 4 = 1) (n : ℕ) :
    V ^ (n % 4) = V ^ n := by
  calc
    V ^ (n % 4) = V ^ (n % 4 + 4 * (n / 4)) := by
      rw [pow_add, pow_mul, hV, one_pow, mul_one]
    _ = V ^ n := congrArg (fun k => V ^ k) (Nat.mod_add_div n 4)

/-- Use at most three copies, regardless of the position of the sub-strip. -/
def framePower (side : Bool) (angle : Angle) (n : ℕ) : List (Move 2) :=
  (List.replicate (n % 4) (frameWord side angle)).flatten

private theorem rowAction_replicate (word : List (Move 2)) (n : ℕ) :
    rowAction (List.replicate n word).flatten = rowAction word ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, pow_succ]
    have happ : rowAction (word ++ (List.replicate n word).flatten) =
        rowAction (List.replicate n word).flatten * rowAction word := by
      simp only [rowAction, batchWord, List.flatMap_append, eval_append]
    rw [happ, ih]

theorem framePower_commutes (side : Bool) (angle : Angle) (n : ℕ) :
    Commute (rowAction (framePower side angle n)) (permutation (column side angle)) := by
  rw [framePower, rowAction_replicate]
  exact (frameWord_commutes side angle).pow_left _

theorem framePower_selected (side : Bool) (angle : Angle) (n : ℕ) (i : Fin 24) :
    rowAction (framePower side angle n) (speffz 2 1 i) =
      (permutation (column side angle) ^ n) (speffz 2 1 i) := by
  rw [framePower, rowAction_replicate, ← pow_mod_four _ (column_pow_four side angle) n]
  generalize n % 4 = k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, frameWord_selected]
    obtain ⟨j, hj⟩ := move_preserves_orbit 2 1 (column side angle) i
    rw [hj, ih]

/-- Conjugating the selected option by the preceding plain turns makes
the other sub-strips cancel once the total number of turns is one modulo four. -/
theorem reassemble {G : Type*} [Group G] (V A : G) (before after : ℕ)
    (hV : V ^ 4 = 1) (hpad : 4 ∣ after + before) :
    V ^ after * (V ^ before * A * (V ^ before)⁻¹) * V ^ before = A := by
  calc
    _ = (V ^ after * V ^ before) * A := by group
    _ = A := by
      rw [← pow_add]
      obtain ⟨k, hk⟩ := hpad
      rw [hk, pow_mul, hV, one_pow, one_mul]

end Rubik.Cube.SlotnetColumnFrame
