module

public import Rubik.NetworkColor
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Composition of selective splitters into full color-sorting networks. -/

@[expose] public section

namespace Rubik.Network

theorem CanSolve.append {S : Type*} {first second : List (Equiv.Perm S)} {q r t : S}
    (h₁ : CanSolve first r q) (h₂ : CanSolve second t r) :
    CanSolve (first ++ second) t q := by
  obtain ⟨steps₁, hsub₁, heq₁⟩ := h₁
  obtain ⟨steps₂, hsub₂, heq₂⟩ := h₂
  refine ⟨steps₁ ++ steps₂, hsub₁.append hsub₂, ?_⟩
  rw [eval_append, Equiv.Perm.mul_apply, heq₁, heq₂]

/-- Transport a selective routing witness through an intertwining map. -/
theorem CanSolve.map_action {S T : Type*} {stages : List (Equiv.Perm S)} {q r : S}
    (h : CanSolve stages r q) (f : S → T) (lift : Equiv.Perm S → Equiv.Perm T)
    (hlift : ∀ p x, f (p x) = lift p (f x)) :
    CanSolve (stages.map lift) (f r) (f q) := by
  obtain ⟨steps, hsub, heq⟩ := h
  refine ⟨steps.map lift, hsub.map lift, ?_⟩
  have hh (w : List (Equiv.Perm S)) (x : S) :
      eval id (w.map lift) (f x) = f (eval id w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons p w ih =>
      simp only [List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq, ← hlift, ih]
  rw [hh, heq]

/-- Two colorings differ only by a reordering of their wires. -/
def Reorders {n : ℕ} {C : Type*} (target q : Fin n → C) : Prop :=
  ∃ p : Equiv.Perm (Fin n), q = target ∘ p

theorem Reorders.trans {n : ℕ} {C : Type*} {target q r : Fin n → C}
    (h₁ : Reorders target q) (h₂ : Reorders q r) : Reorders target r := by
  obtain ⟨p, rfl⟩ := h₁
  obtain ⟨s, rfl⟩ := h₂
  exact ⟨s.trans p, rfl⟩

def wirePermutation {n : ℕ} (swaps : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  eval (fun pair => Equiv.swap pair.1 pair.2) swaps

theorem colorSwap_word {n : ℕ} {C : Type*} (swaps : List (Fin n × Fin n)) (q : Fin n → C) :
    eval colorSwap swaps q = q ∘ (wirePermutation swaps).symm := by
  induction swaps generalizing q with
  | nil => rfl
  | cons p swaps ih =>
    funext i
    rw [eval_cons, Equiv.Perm.mul_apply, ih]
    change q (Equiv.swap p.1 p.2 ((wirePermutation swaps).symm i)) =
      q ((wirePermutation (p :: swaps)).symm i)
    unfold wirePermutation
    rw [eval_cons]
    rfl

private theorem stage_reorders {n : ℕ} {C : Type*}
    (stages : List (List (Fin n × Fin n))) (q : Fin n → C) :
    Reorders q (eval id (colorNetwork stages) q) := by
  induction stages generalizing q with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons s stages ih =>
    have h₁ : Reorders q (eval colorSwap s q) := ⟨(wirePermutation s).symm, colorSwap_word s q⟩
    have h₂ := ih (eval colorSwap s q)
    simpa only [colorNetwork, List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq]
      using h₁.trans h₂

theorem color_routing_reorders {n : ℕ} {C : Type*} (stages : List (List (Fin n × Fin n)))
    {q r : Fin n → C} (h : CanSolve (colorNetwork stages) r q) : Reorders q r := by
  obtain ⟨steps, hsub, hgoal⟩ := h
  obtain ⟨selected, _, rfl⟩ := List.sublist_map_iff.mp hsub
  rw [← hgoal]
  exact stage_reorders selected q

theorem Reorders.cpop_pack {n : ℕ} {C : Type*} {target q : Fin n → C}
    (h : Reorders target q) (flag : C → Bool) :
    (pack (flag ∘ q)).cpop.toNat = (pack (flag ∘ target)).cpop.toNat := by
  obtain ⟨p, rfl⟩ := h
  rw [Network.cpop_pack, Network.cpop_pack]
  exact balanced_permute (flag ∘ target) (flag ∘ target) (fun _ => rfl) p.symm true

/-- Split a coloring of concatenated wire groups into its two restrictions. -/
def groups (n m : ℕ) (C : Type*) :
    (Fin (n + m) → C) ≃ (Fin n → C) × (Fin m → C) where
  toFun q := (q ∘ Fin.castAdd m, q ∘ Fin.natAdd n)
  invFun p := Fin.addCases p.1 p.2
  left_inv q := by funext i; exact Fin.addCases_castAdd_natAdd q i
  right_inv p := by
    apply Prod.ext <;> funext i
    · change Fin.addCases (motive := fun _ => C) p.1 p.2 (i.castAdd m) = p.1 i
      exact Fin.addCases_left i
    · change Fin.addCases (motive := fun _ => C) p.1 p.2 (i.natAdd n) = p.2 i
      exact Fin.addCases_right i

/-- Focus a network on the first group of wires. -/
def onLeft {n m : ℕ} {C : Type*} (p : Equiv.Perm (Fin n → C)) :
    Equiv.Perm (Fin (n + m) → C) :=
  (groups n m C).trans ((p.prodCongr (Equiv.refl _)).trans (groups n m C).symm)

/-- Focus a network on the second group of wires. -/
def onRight {n m : ℕ} {C : Type*} (p : Equiv.Perm (Fin m → C)) :
    Equiv.Perm (Fin (n + m) → C) :=
  (groups n m C).trans (((Equiv.refl _).prodCongr p).trans (groups n m C).symm)

theorem CanSolve.onLeft {n m : ℕ} {C : Type*} {stages : List (Equiv.Perm (Fin n → C))}
    {target q : Fin n → C} (h : CanSolve stages target q) (right : Fin m → C) :
    CanSolve (stages.map onLeft) (Fin.addCases target right) (Fin.addCases q right) :=
  h.map_action (fun q' => (groups n m C).symm (q', right)) Network.onLeft
    (fun p q' => by simp [Network.onLeft])

theorem CanSolve.onRight {n m : ℕ} {C : Type*} {stages : List (Equiv.Perm (Fin m → C))}
    {target q : Fin m → C} (h : CanSolve stages target q) (left : Fin n → C) :
    CanSolve (stages.map onRight) (Fin.addCases left target) (Fin.addCases left q) :=
  h.map_action (fun q' => (groups n m C).symm (left, q')) Network.onRight
    (fun p q' => by simp [Network.onRight])


private theorem Reorders.restrict {n m : ℕ} {C : Type*} {left : Fin n → C} {right : Fin m → C}
    {q : Fin (n + m) → C} (h : Reorders (Fin.addCases left right) q)
    (flag : C → Bool) (hl : ∀ i, flag (left i) = true)
    (hr : ∀ i, flag (right i) = false) (hflag : flag ∘ q = flag ∘ Fin.addCases left right) :
    Reorders left (q ∘ Fin.castAdd m) ∧ Reorders right (q ∘ Fin.natAdd n) := by
  have hf (i : Fin (n + m)) : flag (Fin.addCases left right i) = decide (i.val < n) := by
    refine Fin.addCases (motive := fun i => flag (Fin.addCases left right i) = decide (i.val < n))
      (fun i => ?_) (fun i => ?_) i
    · simp [hl, i.isLt]
    · simp [Fin.addCases_right, hr]
  obtain ⟨p, rfl⟩ := h
  have hp (i : Fin (n + m)) : ((p i).val < n) ↔ i.val < n := by
    have heq := congrFun hflag i
    change flag (Fin.addCases left right (p i)) = flag (Fin.addCases left right i) at heq
    simpa [hf] using heq
  let lp (i : Fin n) : Fin n := (p (Fin.castAdd m i)).castLT ((hp _).2 i.isLt)
  have lp_spec (i : Fin n) : (lp i).castAdd m = p (i.castAdd m) := by simp [lp]
  let rp (i : Fin m) : Fin m :=
    (p (i.natAdd n)).cast (Nat.add_comm n m) |>.subNat n
      (Nat.le_of_not_lt (fun h => by have := (hp _).mp h; simp at this))
  have rp_spec (i : Fin m) : (rp i).natAdd n = p (i.natAdd n) := by
    unfold rp
    exact Fin.natAdd_subNat_cast _
  have lp_inj : Function.Injective lp := by
    intro i j heq
    have hh := congrArg (Fin.castAdd m) heq
    rw [lp_spec, lp_spec] at hh
    exact Fin.castAdd_injective n m (p.injective hh)
  have rp_inj : Function.Injective rp := by
    intro i j heq
    have hh := congrArg (Fin.natAdd n) heq
    rw [rp_spec, rp_spec] at hh
    have he := congrArg Fin.val (p.injective hh)
    simp at he
    exact Fin.ext he
  constructor
  · refine ⟨Equiv.ofBijective lp (Finite.injective_iff_bijective.mp lp_inj), ?_⟩
    funext i
    change Fin.addCases left right (p (i.castAdd m)) = left (lp i)
    rw [← lp_spec, Fin.addCases_left]
  · refine ⟨Equiv.ofBijective rp (Finite.injective_iff_bijective.mp rp_inj), ?_⟩
    funext i
    change Fin.addCases left right (p (i.natAdd n)) = right (rp i)
    rw [← rp_spec, Fin.addCases_right]

/-- The mask of a solved split has all its first `n` bits set. -/
theorem pack_partition {n m : ℕ} {C : Type*} (left : Fin n → C) (right : Fin m → C)
    (flag : C → Bool) (hl : ∀ i, flag (left i) = true)
    (hr : ∀ i, flag (right i) = false) :
    pack (flag ∘ Fin.addCases left right) = pack (fun i : Fin (n + m) => decide (i.val < n)) := by
  congr 1
  funext i
  refine Fin.addCases (motive := fun i => flag (Fin.addCases left right i) = decide (i.val < n))
    (fun i => ?_) (fun i => ?_) i
  · simp [hl, i.isLt]
  · simp [Fin.addCases_right, hr]

/-- A certified binary split followed by two smaller sorting networks sorts
all reorderings of the concatenated target coloring. -/
theorem sort_of_split {n m : ℕ} {C : Type*} (left : Fin n → C) (right : Fin m → C)
    (flag : C → Bool) (hl : ∀ i, flag (left i) = true) (hr : ∀ i, flag (right i) = false)
    (split : List (List (Fin (n + m) × Fin (n + m))))
    (leftStages : List (Equiv.Perm (Fin n → C))) (rightStages : List (Equiv.Perm (Fin m → C)))
    (hcheck : ∀ x : BitVec (n + m),
      x.cpop.toNat = (pack (flag ∘ Fin.addCases left right)).cpop.toNat →
      CanSolve (bitNetwork split) (pack (flag ∘ Fin.addCases left right)) x)
    (hleft : ∀ q, Reorders left q → CanSolve leftStages left q)
    (hright : ∀ q, Reorders right q → CanSolve rightStages right q)
    (q : Fin (n + m) → C) (hq : Reorders (Fin.addCases left right) q) :
    CanSolve (colorNetwork split ++ leftStages.map onLeft ++ rightStages.map onRight)
      (Fin.addCases left right) q := by
  obtain ⟨splitQ, hsplit, hproj⟩ :=
    lift_binary_routing flag split q _ (hcheck _ (hq.cpop_pack flag))
  have hreorder := hq.trans (color_routing_reorders split hsplit)
  have hflag : flag ∘ splitQ = flag ∘ Fin.addCases left right := by
    funext i
    exact (hproj i).trans (getLsbD_pack _ i)
  obtain ⟨hl', hr'⟩ := hreorder.restrict flag hl hr hflag
  have hsortLeft := (hleft _ hl').onLeft (splitQ ∘ Fin.natAdd n)
  have hsortRight := (hright _ hr').onRight left
  have heq : Fin.addCases (splitQ ∘ Fin.castAdd m) (splitQ ∘ Fin.natAdd n) = splitQ :=
    funext (Fin.addCases_castAdd_natAdd splitQ)
  rw [heq] at hsortLeft
  exact (hsplit.append hsortLeft).append hsortRight

end Rubik.Network
