module

public import Rubik.OddExceptionalPackets
import Mathlib.Tactic

/-! Bounded preprocessing packets can be selected in a fixed odd-cube
reference from the colors at one depth. -/

@[expose] public section

namespace Rubik.Cube.Odd

def mapDepthMove {m n : Nat} (depth : Fin (m + 1) → Fin (n + 1)) (t : Move m) : Move n :=
  (t.1, mapCoord depth t.2.1, t.2.2)

def referenceMove {m : Nat} (t : Move m) : Move 1 :=
  mapDepthMove Cube.tagOne t

theorem referenceMove_shared {m : Nat} (t : Move m) (h : scope t = none) :
    scope (referenceMove t) = none := by
  rcases t with ⟨a, _ | ⟨d, b⟩, θ⟩
  · rfl
  · by_cases hd : d = 0 <;> simp_all [referenceMove, mapDepthMove, Cube.tagOne, mapCoord,
      Cube.mapCoord, scope]

theorem referenceMove_sharedAction {m : Nat} (t : Move m) :
    localAction none (referenceMove t) = localAction none t := by
  rcases t with ⟨a, _ | ⟨d, b⟩, θ⟩
  · rfl
  · by_cases hd : d = 0 <;> simp [referenceMove, mapDepthMove, Cube.tagOne, mapCoord,
      Cube.mapCoord, localAction, hd]

theorem referenceMove_localAction {m : Nat} (d : Fin (m + 1)) (t : Move m)
    (h : scope t = none ∨ scope t = some d) :
    permutation (referenceMove t) = localAction (some d) t := by
  rcases t with ⟨a, _ | ⟨j, b⟩, θ⟩
  · rfl
  · by_cases hj : j = 0
    · simp [referenceMove, mapDepthMove, Cube.tagOne, mapCoord, Cube.mapCoord, localAction, hj]
    · have he : j = d := by simpa [scope, hj] using h
      subst d
      simp [referenceMove, mapDepthMove, Cube.tagOne, mapCoord, Cube.mapCoord, localAction, hj]

theorem referenceWord_sharedAction {m : Nat} (w : List (Move m)) :
    eval (localAction none) (w.map referenceMove) = eval (localAction none) w := by
  induction w with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, eval_cons, ih, referenceMove_sharedAction]

theorem referenceWord_localAction {m : Nat} (d : Fin (m + 1)) (w : List (Move m))
    (h : ∀ t ∈ w, scope t = none ∨ scope t = some d) :
    eval permutation (w.map referenceMove) = eval (localAction (some d)) w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, eval_cons, referenceMove_localAction d t (h t List.mem_cons_self),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

def refColors {m : Nat} (d : Fin (m + 1)) (q : State m) : State 1 :=
  q ∘ liftOne d

theorem refColors_execute {m : Nat} {d : Fin (m + 1)} (hd : d ≠ 0)
    (w : List (Move m)) (q : State m) :
    refColors d (execute w q) = refColors d q ∘ (eval (localAction (some d)) w).symm := by
  funext s
  have fixed : (eval permutation w).symm (liftOne d s) =
      liftOne d ((eval (localAction (some d)) w).symm s) := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [← liftOne_word hd, Equiv.apply_symm_apply]
  exact congrArg q fixed

def refPrepCheck (common : Equiv.Perm (Sticker 1)) (q : State 1) (packet : List (Move 1)) : Prop :=
  eval (localAction none) packet = 1 ∧ q ∘ (eval permutation packet * common).symm = solved

theorem referencePreprocess_exists {m : Nat} (scramble : List (Move m)) :
    ∃ (shared : List (Move 1)) (packets : Fin m → List (Move 1)),
      shared.length ≤ exceptionalConstant ∧ (∀ t ∈ shared, scope t = none) ∧
      (∀ i, (packets i).length ≤ exceptionalConstant) ∧
      ∀ i, refPrepCheck (eval permutation shared) (refColors i.succ (execute scramble solved))
        (packets i) := by
  obtain ⟨common, corrections, hlen, hs, each⟩ := exceptional_packets (undo inverse scramble)
  refine ⟨common.map referenceMove, fun i => (corrections i.succ).map referenceMove,
    by simpa only [List.length_map] using hlen, ?_,
    fun i => by simpa only [List.length_map] using (each i.succ).1, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact referenceMove_shared u (hs u hu)
  · intro i
    obtain ⟨_, support, neutral, projection, _⟩ := each i.succ
    have commonEq := referenceWord_localAction i.succ common (fun t ht => Or.inl (hs t ht))
    have localEq := referenceWord_localAction i.succ (corrections i.succ) support
    rw [eval_undo _ _ (localAction_inverse _), eval_append, ← localEq, ← commonEq] at projection
    refine ⟨(referenceWord_sharedAction _).trans neutral, ?_⟩
    rw [refColors_execute (Fin.succ_ne_zero i), projection]
    let g : Equiv.Perm (Sticker 1) := eval (localAction (some i.succ)) scramble
    change (solved ∘ g.symm) ∘ (g⁻¹ : Equiv.Perm (Sticker 1)).symm = solved
    have involution : (g⁻¹ : Equiv.Perm (Sticker 1)).symm = g := inv_inv g
    rw [involution]
    funext s
    exact congrArg (solved : State 1) (g.symm_apply_apply s)

end Rubik.Cube.Odd
