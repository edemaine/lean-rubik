module

public import Rubik.NetworkCompose
import Mathlib.Tactic

/-! Embedding a subnetwork into either block of a larger orbit. -/

@[expose] public section

namespace Rubik.Network

def liftSwaps {n p : ℕ} (f : Fin n → Fin p) (word : List (Fin n × Fin n)) :
    List (Fin p × Fin p) :=
  word.map fun (a, b) => (f a, f b)

private theorem swap_natural {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (a b i : A) :
    Equiv.swap (f a) (f b) (f i) = f (Equiv.swap a b i) := by
  rw [Equiv.swap_apply_def (f a) (f b) (f i), Equiv.swap_apply_def a b i]
  by_cases ha : i = a
  · rw [ite_eq_left (congrArg f ha), ite_eq_left ha]
  · rw [ite_eq_right (fun h => ha (hf h)), ite_eq_right ha]
    by_cases hb : i = b
    · rw [ite_eq_left (congrArg f hb), ite_eq_left hb]
    · rw [ite_eq_right (fun h => hb (hf h)), ite_eq_right hb]

private theorem left_swap {n m : ℕ} {C : Type*} (a b : Fin n) :
    colorSwap (C := C) (a.castAdd m, b.castAdd m) = onLeft (colorSwap (a, b)) := by
  apply Equiv.ext
  intro q
  funext i
  change q (Equiv.swap (a.castAdd m) (b.castAdd m) i) =
    Fin.addCases (motive := fun _ => C)
      (fun j => q ((Equiv.swap a b j).castAdd m)) (q ∘ Fin.natAdd n) i
  refine Fin.addCases (motive := fun i => q (Equiv.swap (a.castAdd m) (b.castAdd m) i) =
      Fin.addCases (motive := fun _ => C)
        (fun j => q ((Equiv.swap a b j).castAdd m)) (q ∘ Fin.natAdd n) i)
    (fun j => ?_) (fun j => ?_) i
  · rw [swap_natural _ (Fin.castAdd_injective n m), Fin.addCases_left]
  · rw [Equiv.swap_apply_of_ne_of_ne, Fin.addCases_right]
    · rfl
    · intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    · intro heq
      have := congrArg Fin.val heq
      simp at this
      omega

private theorem right_swap {n m : ℕ} {C : Type*} (a b : Fin m) :
    colorSwap (C := C) (a.natAdd n, b.natAdd n) = onRight (colorSwap (a, b)) := by
  apply Equiv.ext
  intro q
  funext i
  change q (Equiv.swap (a.natAdd n) (b.natAdd n) i) =
    Fin.addCases (motive := fun _ => C)
      (q ∘ Fin.castAdd m) (fun j => q ((Equiv.swap a b j).natAdd n)) i
  refine Fin.addCases (motive := fun i => q (Equiv.swap (a.natAdd n) (b.natAdd n) i) =
      Fin.addCases (motive := fun _ => C)
        (q ∘ Fin.castAdd m) (fun j => q ((Equiv.swap a b j).natAdd n)) i)
    (fun j => ?_) (fun j => ?_) i
  · rw [Equiv.swap_apply_of_ne_of_ne, Fin.addCases_left]
    · rfl
    · intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
    · intro heq
      have := congrArg Fin.val heq
      simp at this
      omega
  · rw [swap_natural _ (Fin.natAdd_injective m n), Fin.addCases_right]

private theorem onLeft_mul {n m : ℕ} {C : Type*} (p q : Equiv.Perm (Fin n → C)) :
    onLeft (m := m) (p * q) = onLeft p * onLeft q := by
  apply Equiv.ext
  intro x
  simp [onLeft, Equiv.Perm.mul_apply]
  rfl

private theorem onRight_mul {n m : ℕ} {C : Type*} (p q : Equiv.Perm (Fin m → C)) :
    onRight (n := n) (p * q) = onRight p * onRight q := by
  apply Equiv.ext
  intro x
  simp [onRight, Equiv.Perm.mul_apply]
  rfl

theorem colorSwaps_onLeft {n m : ℕ} {C : Type*} (word : List (Fin n × Fin n)) :
    eval (colorSwap (C := C)) (liftSwaps (Fin.castAdd m) word) = onLeft (eval colorSwap word) := by
  induction word with
  | nil =>
    apply Equiv.ext
    intro q
    simp [liftSwaps, onLeft, Equiv.Perm.one_apply]
  | cons p word ih =>
    rcases p with ⟨a, b⟩
    change eval colorSwap ((a.castAdd m, b.castAdd m) :: liftSwaps (Fin.castAdd m) word) = _
    rw [eval_cons, eval_cons, ih, left_swap, onLeft_mul]

theorem colorSwaps_onRight {n m : ℕ} {C : Type*} (word : List (Fin m × Fin m)) :
    eval (colorSwap (C := C)) (liftSwaps (Fin.natAdd n) word) = onRight (eval colorSwap word) := by
  induction word with
  | nil =>
    apply Equiv.ext
    intro q
    simp [liftSwaps, onRight, Equiv.Perm.one_apply]
  | cons p word ih =>
    rcases p with ⟨a, b⟩
    change eval colorSwap ((a.natAdd n, b.natAdd n) :: liftSwaps (Fin.natAdd n) word) = _
    rw [eval_cons, eval_cons, ih, right_swap, onRight_mul]


theorem colorNetwork_onLeft {n m : ℕ} {C : Type*} (stages : List (List (Fin n × Fin n))) :
    colorNetwork (C := C) (stages.map (liftSwaps (Fin.castAdd m))) =
      (colorNetwork stages).map onLeft := by
  simp [colorNetwork, List.map_map, Function.comp_def, colorSwaps_onLeft]

theorem colorNetwork_onRight {n m : ℕ} {C : Type*} (stages : List (List (Fin m × Fin m))) :
    colorNetwork (C := C) (stages.map (liftSwaps (Fin.natAdd n))) =
      (colorNetwork stages).map onRight := by
  simp [colorNetwork, List.map_map, Function.comp_def, colorSwaps_onRight]


/-- Change the numbering of every wire in a selective network. -/
theorem CanSolve.relabelWires {n : ℕ} {C : Type*}
    {stages : List (List (Fin n × Fin n))} {q t : Fin n → C}
    (h : CanSolve (colorNetwork stages) t q) (e : Equiv.Perm (Fin n)) :
    CanSolve (colorNetwork (stages.map (liftSwaps e))) (t ∘ e.symm) (q ∘ e.symm) := by
  let relabel : Equiv.Perm (Fin n → C) := {
    toFun := fun x => x ∘ e.symm
    invFun := fun x => x ∘ e
    left_inv := fun x => funext fun i => congrArg x (e.symm_apply_apply i)
    right_inv := fun x => funext fun i => congrArg x (e.apply_symm_apply i) }
  let lift (p : Equiv.Perm (Fin n → C)) := relabel.symm.trans (p.trans relabel)
  have hswap (a b : Fin n) (x : Fin n → C) :
      relabel (colorSwap (a, b) x) = colorSwap (e a, e b) (relabel x) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change x (Equiv.swap a b (e.symm (e i))) =
      x (e.symm (Equiv.swap (e a) (e b) (e i)))
    rw [swap_natural e e.injective, e.symm_apply_apply, e.symm_apply_apply]
  have hword (w : List (Fin n × Fin n)) (x : Fin n → C) :
      relabel (eval colorSwap w x) = eval colorSwap (liftSwaps e w) (relabel x) := by
    induction w generalizing x with
    | nil => rfl
    | cons p w ih =>
      rcases p with ⟨a, b⟩
      rw [eval_cons, Equiv.Perm.mul_apply, ih (colorSwap (a, b) x), hswap]
      simp [liftSwaps, eval_cons, Equiv.Perm.mul_apply]
  have hnet : (colorNetwork stages).map lift = colorNetwork (stages.map (liftSwaps e)) := by
    simp only [colorNetwork, List.map_map]
    congr 1
    funext w
    apply Equiv.ext
    intro x
    exact (hword w (relabel.symm x)).trans (by rw [relabel.apply_symm_apply]; rfl)
  have hh := h.map_action relabel lift (by intro p x; simp [lift])
  rw [hnet] at hh
  exact hh

end Rubik.Network
