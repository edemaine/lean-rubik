module

public import Rubik.Slotnet59Plan
import Mathlib.Tactic

/-! The column turns of slotnet59 cancel at any depth of the cube. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

private def quarterCount : Angle → ℕ
  | .positive => 1
  | .half => 2
  | .negative => 3

private theorem permutation_pow_quarter {m : ℕ} (a : Axis) (c : Coord m) (δ : Angle) :
    permutation (a, c, δ) = quarter a c ^ quarterCount δ := by
  cases δ <;> apply Equiv.ext <;> intro s <;>
    simp only [permutation, quarterCount, pow_succ, Equiv.Perm.mul_apply] <;> rfl

private theorem quarter_pow_four {m : ℕ} (a : Axis) (c : Coord m) : quarter a c ^ 4 = 1 := by
  apply Equiv.ext
  intro s
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
  exact rotateLayer_four a c s

private def signedSteps (sign : Bool) : List OneTurnStage → ℕ
  | [] => 0
  | t :: ts => (if t.column.2.1.2 = sign then quarterCount t.column.2.2 else 0) + signedSteps sign ts

private theorem allColumns_z : stages.all (fun stage => decide (stage.column.1 = .z)) = true := by
  decide +kernel

private theorem signedSteps_multiple (sign : Bool) : signedSteps sign stages % 4 = 0 := by
  cases sign <;> decide +kernel

private theorem eval_other_depth {m : ℕ} (d : Fin (m + 1)) (ts : List OneTurnStage)
    (haxis : ∀ t ∈ ts, t.column.1 = .z) (s : Sticker m)
    (hdepth : (coordinate .z s.val.1).1 ≠ d) :
    eval permutation (ts.map (fun t => t.columnAt d)) s = s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := haxis t List.mem_cons_self
    have hoff : permutation (t.columnAt d) s = s := by
      unfold OneTurnStage.columnAt
      rw [h]
      exact permutation_off_layer _ _ _ _ (fun he => hdepth (congrArg Prod.fst he))
    rw [List.map_cons, eval_cons, Equiv.Perm.mul_apply, hoff]
    exact ih (fun u hu => haxis u (List.mem_cons_of_mem _ hu))

private theorem eval_current_depth {m : ℕ} (d : Fin (m + 1)) (ts : List OneTurnStage)
    (haxis : ∀ t ∈ ts, t.column.1 = .z) (s : Sticker m) (sign : Bool)
    (hcoord : coordinate .z s.val.1 = (d, sign)) :
    eval permutation (ts.map (fun t => t.columnAt d)) s =
      (quarter .z (d, sign) ^ signedSteps sign ts) s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    let move : Move m := (.z, (d, t.column.2.1.2), t.column.2.2)
    have hmove : t.columnAt d = move := by
      unfold OneTurnStage.columnAt move
      rw [haxis t List.mem_cons_self]
    have hcoord' : coordinate .z (permutation move s).val.1 = (d, sign) := by
      rw [show coordinate .z (permutation move s).val.1 = coordinate .z s.val.1 from
        coordinate_permutation _ _ _ _, hcoord]
    rw [List.map_cons, eval_cons, Equiv.Perm.mul_apply, hmove,
      ih (fun u hu => haxis u (List.mem_cons_of_mem _ hu)) (permutation move s) hcoord']
    by_cases hs : t.column.2.1.2 = sign
    · have hp : permutation move = quarter .z (d, sign) ^ quarterCount t.column.2.2 := by
        unfold move
        rw [hs, permutation_pow_quarter]
      rw [hp, signedSteps, ite_eq_left hs, add_comm (quarterCount t.column.2.2) (signedSteps sign ts),
        pow_add, Equiv.Perm.mul_apply]
    · have hoff : permutation move s = s :=
        permutation_off_layer _ _ _ _ (fun he => hs ((congrArg Prod.snd (hcoord.symm.trans he)).symm))
      rw [hoff, signedSteps, ite_eq_right hs, zero_add]

/-- Across all 59 stages, the plain turns of each column cancel at every sticker. -/
theorem columns_cancel_at {m : ℕ} (d : Fin (m + 1)) :
    eval permutation (stages.map (fun t => t.columnAt d)) = 1 := by
  apply Equiv.ext
  intro s
  have ha (t : OneTurnStage) (ht : t ∈ stages) : t.column.1 = .z :=
    of_decide_eq_true (List.all_eq_true.mp allColumns_z t ht)
  by_cases hd : (coordinate .z s.val.1).1 = d
  · let sign := (coordinate .z s.val.1).2
    have hc : coordinate .z s.val.1 = (d, sign) := Prod.ext hd rfl
    rw [eval_current_depth d stages ha s sign hc]
    have hn : signedSteps sign stages / 4 * 4 = signedSteps sign stages := by
      have hmod := signedSteps_multiple sign
      have hdiv := Nat.div_add_mod (signedSteps sign stages) 4
      omega
    rw [← hn, Nat.mul_comm (signedSteps sign stages / 4) 4, pow_mul, quarter_pow_four, one_pow]
  · exact eval_other_depth d stages ha s hd

end Rubik.Cube.Slotnet59
