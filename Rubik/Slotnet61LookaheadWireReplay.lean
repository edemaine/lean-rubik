module

public import Rubik.Slotnet61LookaheadFinisherCircuit
import Mathlib.Tactic

/-! Reuse the two adjacent Pascal entries when scattering the input,
then replay using one packed natural per wire. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose Rubik.PackedDigits

/-- Evaluate each plane once before passing the indexed family to its consumer. -/
def withPlanes {n : Nat} {α : Type} (data : Fin n → Nat) (use : (Fin n → Nat) → α) : α :=
  Finisher.collect data (List.finRange n) fun planes =>
    use (fun i => planes[i.val]?.getD 0)

theorem withPlanes_eq {n : Nat} {α : Type} (data : Fin n → Nat)
    (use : (Fin n → Nat) → α) : withPlanes data use = use data := by
  rw [withPlanes, Finisher.collect_eq]
  congr 1
  funext i
  simp

def scatterEntry (left right : Nat → Bool) (wire n : Nat) (previous : Nat → Nat) :
    Nat → Nat
  | 0 => if right wire then 1 else 0
  | k + 1 =>
    let low := Nat.fast_choose n (k + 1)
    let high := Nat.fast_choose n k
    if wire = n then
      appendBitmap low (if right (n - (k + 1)) then 2 ^ low - 1 else 0)
        (if left k then 2 ^ high - 1 else 0)
    else appendBitmap low (previous (k + 1)) (previous k)

/-- For one wire, build each Pascal row only up to the requested weight. -/
def withScatterRow {α : Type} (left right : Nat → Bool) (wire limit : Nat) :
    Nat → ((Fin (limit + 1) → Nat) → α) → α
  | 0, use => use (fun _ => 0)
  | n + 1, use =>
    withScatterRow left right wire limit n fun previous =>
      withPlanes
        (fun i => scatterEntry left right wire n
          (fun k => if hk : k < limit + 1 then previous ⟨k, hk⟩ else 0) i.val)
        use

theorem withScatterRow_eq {α : Type} (left right : Nat → Bool) (wire limit n : Nat)
    (use : (Fin (limit + 1) → Nat) → α) :
    withScatterRow left right wire limit n use =
      use (fun k => scatterPlane left right n k.val wire) := by
  induction n generalizing use with
  | zero => rfl
  | succ n ih =>
    rw [withScatterRow, ih, withPlanes_eq]
    congr 1
    funext i
    obtain ⟨k, bound⟩ := i
    cases k with
    | zero => rfl
    | succ k =>
      have smaller : k < limit + 1 := Nat.lt_of_succ_lt bound
      simp only [scatterEntry, scatterPlane, bound, smaller, dite_true]

/-- Force the activation plane and each output wire before recursing to the next stage. -/
def withRunPlanes {n : Nat} {α : Type} : List (SwapOptions n) → List Nat →
    (Fin n → Nat) → ((Fin n → Nat) → α) → α
  | stage :: stages, activation :: activations, data, use =>
    forceNat activation fun mask =>
      withPlanes (actPlane stage mask data) fun next =>
        withRunPlanes stages activations next use
  | _, _, data, use => use data

theorem withRunPlanes_eq {n : Nat} {α : Type} (stages : List (SwapOptions n))
    (activations : List Nat) (data : Fin n → Nat) (use : (Fin n → Nat) → α) :
    withRunPlanes stages activations data use = use (runPlanes stages activations data) := by
  induction stages generalizing activations data with
  | nil => rfl
  | cons stage stages ih =>
    cases activations <;> simp only [withRunPlanes, forceNat_eq, withPlanes_eq, ih, runPlanes]

end Rubik.Cube.Slotnet61.Lookahead
