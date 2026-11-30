module

public import Rubik.Slotnet59Plan
public import Rubik.SliceWordReduce
import Mathlib.Tactic

/-! A list of parallel column turns cancels if the turns on each side
sum to zero modulo four. -/

@[expose] public section

namespace Rubik.Cube.ColumnSchedule

def quarterCount : Angle → ℕ
  | .positive => 1
  | .half => 2
  | .negative => 3

private theorem permutation_pow_quarter {m : ℕ} (a : Axis) (c : Coord m) (δ : Angle) :
    permutation (a, c, δ) = quarter a c ^ quarterCount δ := by
  cases δ <;> apply Equiv.ext <;> intro s <;>
    simp only [permutation, quarterCount, pow_succ, Equiv.Perm.mul_apply] <;> rfl

def signedSteps (sign : Bool) : List OneTurnStage → ℕ
  | [] => 0
  | t :: ts => (if t.column.2.1.2 = sign then quarterCount t.column.2.2 else 0) + signedSteps sign ts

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

theorem cancel_at {m : ℕ} (stages : List OneTurnStage)
    (ha : ∀ t ∈ stages, t.column.1 = .z) (hsteps : ∀ sign, signedSteps sign stages % 4 = 0)
    (d : Fin (m + 1)) :
    eval permutation (stages.map (fun t => t.columnAt d)) = 1 := by
  apply Equiv.ext
  intro s
  by_cases hd : (coordinate .z s.val.1).1 = d
  · let sign := (coordinate .z s.val.1).2
    have hc : coordinate .z s.val.1 = (d, sign) := Prod.ext hd rfl
    rw [eval_current_depth d stages ha s sign hc]
    have hn : signedSteps sign stages / 4 * 4 = signedSteps sign stages := by
      have hmod := hsteps sign
      have hdiv := Nat.div_add_mod (signedSteps sign stages) 4
      omega
    rw [← hn, Nat.mul_comm (signedSteps sign stages / 4) 4, pow_mul, quarter_pow_four, one_pow]
  · exact eval_other_depth d stages ha s hd

private theorem eval_column_blocks {m : ℕ} (cols : List (Fin (m + 1))) (hn : cols.Nodup)
    (ts : List OneTurnStage) (ha : ∀ t ∈ ts, t.column.1 = .z) (s : Sticker m) :
    let d := (coordinate .z s.val.1).1
    eval permutation (ts.flatMap fun t => cols.map t.columnAt) s =
      if d ∈ cols then eval permutation (ts.map fun t => t.columnAt d) s else s := by
  dsimp only
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    let d := (coordinate .z s.val.1).1
    have haxis := ha t List.mem_cons_self
    have hblock : eval permutation (cols.map t.columnAt) s =
        if d ∈ cols then permutation (t.columnAt d) s else s := by
      change eval permutation (layerWord t.column.1 t.column.2.1.2 t.column.2.2 cols) s = _
      rw [eval_layerWord _ _ _ _ hn, haxis]
      by_cases hm : d ∈ cols
      · rw [ite_eq_left hm]
        by_cases hsign : (coordinate .z s.val.1).2 = t.column.2.1.2
        · rw [ite_eq_left ⟨hm, hsign⟩]
          unfold OneTurnStage.columnAt
          rw [haxis, ← hsign]
        · rw [ite_eq_right (fun h => hsign h.2)]
          symm
          unfold OneTurnStage.columnAt
          rw [haxis]
          exact permutation_off_layer _ _ _ _ (fun h => hsign (congrArg Prod.snd h))
      · rw [ite_eq_right hm, ite_eq_right (fun h => hm h.1)]
    simp only [List.flatMap_cons, List.map_cons, eval_append, eval_cons, Equiv.Perm.mul_apply]
    rw [hblock]
    by_cases hm : d ∈ cols
    · rw [ite_eq_left hm, ite_eq_left hm,
        ih (fun u hu => ha u (List.mem_cons_of_mem _ hu))]
      have hcoord : coordinate .z (permutation (t.columnAt d) s).val.1 =
          coordinate .z s.val.1 := by
        unfold OneTurnStage.columnAt
        rw [haxis, coordinate_permutation]
      rw [hcoord, ite_eq_left hm]
    · rw [ite_eq_right hm, ite_eq_right hm, ih (fun u hu => ha u (List.mem_cons_of_mem _ hu)),
        ite_eq_right hm]

/-- The full sequence of parallel column blocks restores every sticker. -/
theorem cancel_over {m : ℕ} (stages : List OneTurnStage)
    (ha : ∀ t ∈ stages, t.column.1 = .z) (hsteps : ∀ sign, signedSteps sign stages % 4 = 0)
    (cols : List (Fin (m + 1))) (hn : cols.Nodup) :
    eval permutation (stages.flatMap fun t => cols.map t.columnAt) = 1 := by
  apply Equiv.ext
  intro s
  rw [eval_column_blocks cols hn stages ha, cancel_at stages ha hsteps]
  split <;> rfl

end Rubik.Cube.ColumnSchedule
