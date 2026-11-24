module

public import Rubik.CenterPreprocessLocal
import Mathlib.Tactic

/-! Preprocessing uses the same bounded reference search at every depth.
The candidates can be chosen using the local input colors. -/

@[expose] public section

namespace Rubik.Cube

def depthWord {m : ℕ} (d : Fin (m + 1)) (w : List (Move 1)) : List (Move m) :=
  w.map (mapMove (untagDepth d))

theorem depthWord_scope {m : ℕ} (d : Fin (m + 1)) (w : List (Move 1)) (t : Move m)
    (ht : t ∈ depthWord d w) : t.2.1.1 = 0 ∨ t.2.1.1 = d := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
  change untagDepth d v.2.1.1 = 0 ∨ untagDepth d v.2.1.1 = d
  generalize v.2.1.1 = a
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

def refColors {m : ℕ} (d : Fin (m + 1)) (q : State m) : State 1 :=
  q ∘ liftOne d

theorem refColors_solved {m : ℕ} (d : Fin (m + 1)) : refColors d (solved : State m) = solved := rfl

theorem refColors_execute {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (q : State m) (w : List (Move m)) :
    refColors d (execute w q) = refColors d q ∘ (eval (projectMove d) w).symm := by
  funext s
  have h : (eval permutation w).symm (liftOne d s) =
      liftOne d ((eval (projectMove d) w).symm s) := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [← liftOne_projectWord hd, Equiv.apply_symm_apply]
  exact congrArg q h

private theorem tagOne_untag_local {m : ℕ} {d v : Fin (m + 1)} (h : v = 0 ∨ v = d) :
    untagDepth d (tagOne v) = v := by
  by_cases hv : v = 0
  · simp [hv, tagOne, untagDepth]
  · have he := h.resolve_left hv
    rw [he] at hv ⊢
    simp [tagOne, hv, untagDepth]

theorem depthWord_recover {m : ℕ} (d : Fin (m + 1)) (w : List (Move m))
    (h : ∀ t ∈ w, t.2.1.1 = 0 ∨ t.2.1.1 = d) :
    depthWord d (w.map (mapMove tagOne)) = w := by
  induction w with
  | nil => rfl
  | cons t v ih =>
    simp only [depthWord, List.map_cons] at ih ⊢
    rw [ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rcases t with ⟨a, ⟨j,b⟩, θ⟩
    have ht := tagOne_untag_local (h (a, (j,b), θ) (by simp))
    simp [mapMove, mapCoord, ht]

theorem project_depthWord {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (w : List (Move 1)) :
    eval (projectMove d) (depthWord d w) = eval permutation w := by
  induction w with
  | nil => rfl
  | cons t v ih =>
    change eval (projectMove d) (mapMove (untagDepth d) t :: depthWord d v) = _
    rw [eval_cons, eval_cons, ih]
    rcases t with ⟨a, ⟨j,b⟩, θ⟩
    fin_cases j <;> simp [projectMove, mapMove, mapCoord, untagDepth, hd]

theorem project_zero_depthWord {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0)
    (w : List (Move 1)) :
    eval (projectMove 0) (depthWord d w) = eval (projectMove 0) w := by
  induction w with
  | nil => rfl
  | cons t v ih =>
    change eval (projectMove 0) (mapMove (untagDepth d) t :: depthWord d v) = _
    rw [eval_cons, eval_cons, ih]
    rcases t with ⟨a, ⟨j,b⟩, θ⟩
    fin_cases j <;> simp [projectMove, mapMove, mapCoord, untagDepth, hd]

private theorem project_common {m : ℕ} (d : Fin (m + 1)) (w : List (Move 1))
    (h : ∀ t ∈ w, t.2.1.1 = 0) :
    eval (projectMove d) (depthWord 0 w) = eval permutation w := by
  induction w with
  | nil => rfl
  | cons t v ih =>
    change eval (projectMove d) (mapMove (untagDepth 0) t :: depthWord 0 v) = _
    rw [eval_cons, eval_cons, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    have ht := h t (by simp)
    rcases t with ⟨a, ⟨j,b⟩, θ⟩
    change j = 0 at ht
    subst j
    rfl

def refPrepCheck (p : Equiv.Perm (Sticker 1)) (q : State 1) (block : List (Move 1)) : Prop :=
  eval (projectMove 0) block = 1 ∧ q ∘ (eval permutation block * p).symm = solved

/-- Candidate words can be checked entirely in the fixed reference model. -/
theorem refPrepCheck_iff {m : ℕ} (q : State m) (pre : List (Move 1))
    (h : ∀ t ∈ pre, t.2.1.1 = 0) (blocks : Fin m → List (Move 1)) :
    (∀ i, refPrepCheck (eval permutation pre) (refColors i.succ q) (blocks i)) ↔
      (∀ i, eval (projectMove 0) (depthWord i.succ (blocks i)) = 1) ∧
      LocalPrepCorrect q (depthWord 0 pre) (fun i => depthWord i.succ (blocks i)) := by
  have hcase (i : Fin m) :
      refColors i.succ (execute (depthWord 0 pre ++ depthWord i.succ (blocks i)) q) =
        refColors i.succ q ∘ (eval permutation (blocks i) * eval permutation pre).symm := by
    rw [refColors_execute (Fin.succ_ne_zero i), eval_append, project_common i.succ _ h,
      project_depthWord (Fin.succ_ne_zero i)]
  constructor
  · intro ha
    refine ⟨fun i => (project_zero_depthWord (Fin.succ_ne_zero i) _).trans (ha i).1, ?_⟩
    intro i s
    exact congrFun ((hcase i).trans (ha i).2) s
  · rintro ⟨ha, hb⟩ i
    refine ⟨(project_zero_depthWord (Fin.succ_ne_zero i) _).symm.trans (ha i), ?_⟩
    refine (hcase i).symm.trans ?_
    funext s
    exact hb i s


theorem referencePreprocess_exists {m : ℕ} (scramble : List (Move m)) :
    ∃ (pre : List (Move 1)) (blocks : Fin m → List (Move 1)),
      pre.length ≤ exceptionalConstant ∧ (∀ t ∈ pre, t.2.1.1 = 0) ∧
      (∀ i, (blocks i).length ≤ exceptionalConstant) ∧
      ∀ i, refPrepCheck (eval permutation pre) (refColors i.succ (execute scramble solved)) (blocks i) := by
  obtain ⟨p, bs, hp, hout, hl, hs, hzero, hc⟩ := localPreprocess_exists scramble
  let pre := p.map (mapMove tagOne)
  let blocks := fun i : Fin m => (bs i).map (mapMove tagOne)
  have hr (i : Fin m) : depthWord i.succ (blocks i) = bs i := depthWord_recover i.succ _ (hs i)
  have hpre : depthWord (0 : Fin (m + 1)) pre = p := depthWord_recover 0 _ (fun t ht => Or.inl (hout t ht))
  have hpo : ∀ t ∈ pre, t.2.1.1 = 0 := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    change tagOne v.2.1.1 = 0
    rw [hout v hv]
    rfl
  refine ⟨pre, blocks, by simpa [pre] using hp, hpo, fun i => by simpa [blocks] using hl i, ?_⟩
  apply (refPrepCheck_iff (execute scramble solved) pre hpo blocks).mpr
  refine ⟨fun i => (hr i).symm ▸ hzero i, ?_⟩
  simpa only [hpre, hr] using hc

end Rubik.Cube
