module

public import Rubik.NetworkCompose
public import Rubik.TwoOptionNetwork

/-! Binary projections split a two-option network into independent sorting
problems on smaller wire groups. -/

@[expose] public section

namespace Rubik.TwoOptionNetwork

open Network

theorem Routes.append {S : Type*} {first last : List (Bool → Equiv.Perm S)} {q r t : S}
    (hfirst : Routes first q r) (hlast : Routes last r t) : Routes (first ++ last) q t := by
  induction first generalizing q with
  | nil =>
    change q = r at hfirst
    simpa only [List.nil_append, hfirst] using hlast
  | cons stage rest ih =>
    obtain ⟨b, h⟩ := hfirst
    exact ⟨b, ih h⟩

theorem Routes.mapAction {S T : Type*} {stages : List (Bool → Equiv.Perm S)} {q r : S}
    (h : Routes stages q r) (f : S → T) (lift : Equiv.Perm S → Equiv.Perm T)
    (commutes : ∀ p x, f (p x) = lift p (f x)) :
    Routes (stages.map fun stage b => lift (stage b)) (f q) (f r) := by
  induction stages generalizing q with
  | nil =>
    change q = r at h
    exact congrArg f h
  | cons stage rest ih =>
    obtain ⟨b, hb⟩ := h
    refine ⟨b, ?_⟩
    rw [← commutes]
    exact ih hb

theorem colorRoutes_reorders {n : ℕ} {C : Type*}
    (stages : List (Bool → List (Fin n × Fin n))) {q r : Fin n → C}
    (h : Routes (stages.map fun options b => Rubik.eval colorSwap (options b)) q r) :
    Reorders q r := by
  induction stages generalizing q with
  | nil =>
    change q = r at h
    subst r
    exact ⟨Equiv.refl _, rfl⟩
  | cons options rest ih =>
    obtain ⟨b, hb⟩ := h
    have stage : Reorders q (Rubik.eval colorSwap (options b) q) :=
      ⟨(wirePermutation (options b)).symm, colorSwap_word (options b) q⟩
    exact stage.trans (ih hb)

/-- After a binary split, route the two restrictions independently. -/
theorem sort_of_split {n m : ℕ} {C : Type*} (left : Fin n → C) (right : Fin m → C)
    (flag : C → Bool) (hl : ∀ i, flag (left i) = true) (hr : ∀ i, flag (right i) = false)
    (split : List (Bool → List (Fin (n + m) × Fin (n + m))))
    (leftStages : List (Bool → Equiv.Perm (Fin n → C)))
    (rightStages : List (Bool → Equiv.Perm (Fin m → C)))
    (hcheck : ∀ x : BitVec (n + m),
      x.cpop.toNat = (pack (flag ∘ Fin.addCases left right)).cpop.toNat →
      Routes (split.map fun options b => Rubik.eval bitSwap (options b))
        x (pack (flag ∘ Fin.addCases left right)))
    (hleft : ∀ q, Reorders left q → Routes leftStages q left)
    (hright : ∀ q, Reorders right q → Routes rightStages q right)
    (q : Fin (n + m) → C) (hq : Reorders (Fin.addCases left right) q) :
    Routes ((split.map fun options b => Rubik.eval colorSwap (options b)) ++
      (leftStages.map fun stage b => onLeft (stage b)) ++
      (rightStages.map fun stage b => onRight (stage b))) q (Fin.addCases left right) := by
  obtain ⟨splitQ, hsplit, hproj⟩ := Routes.lift
    (fun options b => Rubik.eval colorSwap (options b))
    (fun options b => Rubik.eval bitSwap (options b))
    (fun q => pack (flag ∘ q)) (fun options b q => packing_commutes flag (options b) q)
    split q _ (hcheck _ (hq.cpop_pack flag))
  have hreorder := hq.trans (colorRoutes_reorders split hsplit)
  have hflag : flag ∘ splitQ = flag ∘ Fin.addCases left right := by
    funext i
    simpa only [getLsbD_pack] using congrArg (fun bits : BitVec (n + m) => bits.getLsbD i.val) hproj
  obtain ⟨hl', hr'⟩ := hreorder.restrict flag hl hr hflag
  have hsortLeft := (hleft _ hl').mapAction (fun q' => (groups n m C).symm (q', splitQ ∘ Fin.natAdd n))
    onLeft (fun p q' => by simp [onLeft])
  have hsortRight := (hright _ hr').mapAction (fun q' => (groups n m C).symm (left, q'))
    onRight (fun p q' => by simp [onRight])
  have hsplitQ : (groups n m C).symm (splitQ ∘ Fin.castAdd m, splitQ ∘ Fin.natAdd n) = splitQ :=
    (groups n m C).symm_apply_apply splitQ
  rw [hsplitQ] at hsortLeft
  exact (hsplit.append hsortLeft).append hsortRight

end Rubik.TwoOptionNetwork
