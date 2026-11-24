module

public import Rubik.DiscreteNetwork
public import Rubik.CompactStrips
public meta import Rubik.DiscreteNetwork
import Mathlib.Tactic

/-! Amortize a stage's outer conjugation across all of its rectangles. -/

@[expose] public section

namespace Rubik.Cube.CompactCenter

open Network RectangleStage

/-- Count matching outer turns at opposite ends of the reference word. -/
def conjugationLength : ℕ → List (Move 2) → ℕ
  | n + 1, t :: ts =>
    if t.2.1.1 == 0 && ts.getLast? == some (inverse t) then
      conjugationLength n ts.dropLast + 1 else 0
  | _, _ => 0

def outerSetup (w : List (Move 2)) : List (Move 2) := w.take (conjugationLength w.length w)

def core (w : List (Move 2)) : List (Move 2) :=
  let n := conjugationLength w.length w
  (w.drop n).take (w.length - 2 * n)

def validFactor (w : List (Move 2)) : Bool :=
  (outerSetup w).all (fun t => t.2.1.1 == 0) && (w == outerSetup w ++ core w ++ undo inverse (outerSetup w))

def stageWords : List (List (Move 2)) :=
  DiscreteNetwork.firstWords ++ DiscreteNetwork.leftWords ++ DiscreteNetwork.restWords ++
    DiscreteNetwork.middleWords ++ DiscreteNetwork.rightWords

private theorem stageWords_eq :
    DiscreteNetwork.templates.map StageTemplate.word = stageWords := by
  unfold DiscreteNetwork.templates
  rw [List.map_map]
  change (stageWords.zip (DiscreteNetwork.logicalSwaps.map (liftSwaps DiscreteNetwork.wireOrder))).map Prod.fst = _
  apply List.map_fst_zip
  decide +kernel

set_option maxRecDepth 8192 in
theorem factors : stageWords.all validFactor = true := by
  decide +kernel

theorem factor_spec (t : StageTemplate) (ht : t ∈ DiscreteNetwork.templates) :
    (∀ v ∈ outerSetup t.word, v.2.1.1 = 0) ∧
      t.word = outerSetup t.word ++ core t.word ++ undo inverse (outerSetup t.word) := by
  have hm : t.word ∈ stageWords := by
    rw [← stageWords_eq]
    exact List.mem_map_of_mem ht
  have h := List.all_eq_true.mp factors t.word hm
  simp only [validFactor, Bool.and_eq_true_iff, beq_iff_eq] at h
  exact ⟨fun v hv => beq_iff_eq.mp (List.all_eq_true.mp h.1 v hv), h.2⟩

abbrev outerTag (t : Move 2) : Bool := t.2.1.1 == 0
abbrev rowTag (t : Move 2) : Bool := t.2.1.1 == 1
abbrev colTag (t : Move 2) : Bool := t.2.1.1 == 2

def charge (m : ℕ) (w : List (Move 2)) : ℕ → ℕ :=
  let u := core w
  stripCharge m (u.countP outerTag) (u.countP rowTag) (u.countP colTag)

def balancedCharge (f : ℕ → ℕ) (m k : ℕ) : ℕ :=
  m % k * f (m / k + 1) + (k - m % k) * f (m / k)

theorem balancedCharge_eq (f : ℕ → ℕ) (m k : ℕ) :
    balancedCharge f m k = ((balancedWidths m k).map f).sum := by
  simp [balancedCharge, balancedWidths, List.sum_replicate]

def chooseStrips (m : ℕ) (w : List (Move 2)) (hm : 0 < m) : ℕ :=
  let f := charge m w
  (candidateStripCounts m).minOn (balancedCharge f m)
    (List.ne_nil_of_mem (mem_candidateStripCounts.mpr (show 0 < 1 ∧ 1 ≤ m by omega)))

def widths (m : ℕ) (w : List (Move 2)) : List ℕ :=
  if h : 0 < m then balancedWidths m (chooseStrips m w h) else []

theorem widths_sum (m : ℕ) (w : List (Move 2)) : (widths m w).sum = m := by
  by_cases h : 0 < m
  · have hk : chooseStrips m w h ∈ candidateStripCounts m := List.minOn_mem
    rw [widths, dite_eq_left h, balancedWidths_sum (mem_candidateStripCounts.mp hk).1]
  · have hm : m = 0 := by omega
    simp [hm, widths]

def stageCost (m : ℕ) (w : List (Move 2)) : ℕ :=
  2 * (outerSetup w).length +
    ((candidateStripCounts m).map (balancedCharge (charge m w) m)).min?.getD 0

theorem stageCost_eq (m : ℕ) (w : List (Move 2)) :
    stageCost m w = 2 * (outerSetup w).length + ((widths m w).map (charge m w)).sum := by
  by_cases hm : 0 < m
  · let f := balancedCharge (charge m w) m
    have hmin : ((candidateStripCounts m).map f).min? = some (f (chooseStrips m w hm)) := by
      refine List.min?_eq_some_iff.mpr ⟨List.mem_map.mpr ⟨_, List.minOn_mem, rfl⟩, ?_⟩
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact List.apply_minOn_le_of_mem hk
    change 2 * (outerSetup w).length + ((candidateStripCounts m).map f).min?.getD 0 = _
    rw [hmin, widths, dite_eq_left hm, ← balancedCharge_eq]
    rfl
  · have hzero : m = 0 := by omega
    subst m
    simp [stageCost, widths, candidateStripCounts]

def centerCost (m : ℕ) : ℕ :=
  (stageWords.map (stageCost m)).sum

private theorem batch_append {m : ℕ} (r c : List (Fin (m + 1))) (u v : List (Move 2)) :
    batchWord r c (u ++ v) = batchWord r c u ++ batchWord r c v := by
  simp [batchWord]

def outerTurn {m : ℕ} (t : Move 2) : Move m :=
  (t.1, (0,t.2.1.2), t.2.2)

private theorem batch_outer {m : ℕ} (r c : List (Fin (m + 1))) (w : List (Move 2))
    (hw : ∀ t ∈ w, t.2.1.1 = 0) : batchWord r c w = w.map (outerTurn (m := m)) := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    have h := hw t (by simp)
    change expandReferenceTurn r c t ++ batchWord r c ts = _
    rw [ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
    simp [expandReferenceTurn, h, depthsFor, layerWord, outerTurn]

private theorem outer_inverse {m : ℕ} (t : Move 2) :
    outerTurn (inverse t) = inverse (outerTurn (m := m) t) := by
  rcases t with ⟨a, ⟨d,b⟩, θ⟩
  cases θ <;> rfl

def expand {m : ℕ} (w : List (Move 2)) (r : Finset (Fin m) × Finset (Fin m)) :
    List (Move m) := batchWord (depthList r.1) (depthList r.2) w

private theorem expand_factor {m : ℕ} (t : StageTemplate) (ht : t ∈ DiscreteNetwork.templates)
    (r : Finset (Fin m) × Finset (Fin m)) :
    expand t.word r = (outerSetup t.word).map outerTurn ++ expand (core t.word) r ++
      undo inverse ((outerSetup t.word).map outerTurn) := by
  obtain ⟨ho, hw⟩ := factor_spec t ht
  conv_lhs => rw [expand, hw, batch_append, batch_append]
  rw [batch_outer _ _ _ ho]
  congr 1
  rw [batch_outer]
  · simp [undo, List.map_map, Function.comp_def, outer_inverse]
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    have h := ho a (List.mem_reverse.mp ha)
    rcases a with ⟨a, ⟨d,b⟩, θ⟩
    cases θ <;> exact h

/-- The factored physical word uses only one pair of outer conjugations. -/
noncomputable def stageWord {m : ℕ} (w : List (Move 2)) (hit : Fin m → Fin m → Bool) :
    List (Move m) :=
  let pre := (outerSetup w).map outerTurn
  pre ++ ((rectanglesFor hit (widths m w)).flatMap (expand (core w))) ++ undo inverse pre

private theorem eval_compact {m : ℕ} (t : StageTemplate) (ht : t ∈ DiscreteNetwork.templates)
    (rs : List (Finset (Fin m) × Finset (Fin m))) :
    let pre := (outerSetup t.word).map (outerTurn (m := m))
    eval permutation (pre ++ rs.flatMap (expand (core t.word)) ++ undo inverse pre) =
      eval permutation (rs.flatMap (expand t.word)) := by
  intro pre
  have he (r : Finset (Fin m) × Finset (Fin m)) :
      eval permutation (expand t.word r) =
        (eval permutation pre)⁻¹ * eval permutation (expand (core t.word) r) * eval permutation pre := by
    rw [expand_factor t ht r, eval_append, eval_append, eval_undo _ _ inverse_perm, mul_assoc]
  simp only [eval_append, eval_undo _ _ inverse_perm]
  induction rs with
  | nil => simp [eval_nil]
  | cons r rs ih =>
    simp only [List.flatMap_cons, eval_append, he, ← ih]
    group

theorem stageWord_action {m : ℕ} (t : StageTemplate) (ht : t ∈ DiscreteNetwork.templates)
    (q : State m) (hit : Fin m → Fin m → Bool) (i j : Fin m) :
    (fullCenterGrid m).cell (execute (stageWord t.word hit) q) i j =
      if hit i j then permute (wirePermutation t.swaps) ((fullCenterGrid m).cell q i j)
      else (fullCenterGrid m).cell q i j := by
  have hc := List.all_eq_true.mp DiscreteNetwork.geometry t ht
  have he := eval_compact t ht (rectanglesFor hit (widths m t.word))
  have heq : execute (stageWord t.word hit) q =
      execute ((rectanglesFor hit (widths m t.word)).flatMap (expand t.word)) q :=
    congrArg (fun p : Equiv.Perm (Sticker m) => q ∘ p.symm) he
  rw [heq]
  exact execute_rectanglesFor (fullStage m t.word (wirePermutation t.swaps) hc) hit _ (widths_sum _ _) q i j

theorem stageWord_fixed {m : ℕ} (t : StageTemplate) (ht : t ∈ DiscreteNetwork.templates)
    (hit : Fin m → Fin m → Bool) (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s)
    (hdiag : ∀ k : Fin 24, speffz i.succ i.succ k ≠ s) :
    eval permutation (stageWord t.word hit) s = s := by
  have hc := List.all_eq_true.mp DiscreteNetwork.geometry t ht
  unfold stageWord
  rw [eval_compact t ht]
  induction rectanglesFor hit (widths m t.word) with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply]
    rw [show eval permutation (expand t.word r) s = s from fullBatch_fixed t.word _ hc _ _ i s hs hdiag]
    exact ih

theorem stageWord_length {m : ℕ} (w : List (Move 2)) (hit : Fin m → Fin m → Bool) :
    (stageWord w hit).length ≤ stageCost m w := by
  let u := core w
  have h := rectanglesFor_length_le m (u.countP outerTag) (u.countP rowTag) (u.countP colTag) hit
    (widths m w) (expand u) (by intro r; rw [expand, batchWord_length]; simp [depthList])
  simp only [stageWord, List.length_append, List.length_map, undo_length, stageCost_eq]
  change _ ≤ 2 * (outerSetup w).length + _
  dsimp only [charge, u] at h ⊢
  omega


def stage {m : ℕ} (t : {t : StageTemplate // t ∈ DiscreteNetwork.templates}) :
    RectangleStage (fullCenterGrid m) :=
  fullStage m t.val.word (wirePermutation t.val.swaps)
    (List.all_eq_true.mp DiscreteNetwork.geometry t.val t.property)

private theorem selections {m : ℕ} {T : Type*}
    (realize : T → RectangleStage (fullCenterGrid m)) (p : T → Equiv.Perm (Fin 24 → Color))
    (ha : ∀ t, (realize t).action = p t) {xs ys : List T} (h : xs.Sublist ys) (q : Fin 24 → Color) :
    ∃ mask : ℕ → Bool, executeSelected (ys.map realize) mask q = eval id (xs.map p) q := by
  induction h generalizing q with
  | slnil => exact ⟨fun _ => false, rfl⟩
  | cons t h ih =>
    obtain ⟨mask, hmask⟩ := ih q
    exact ⟨fun n => Nat.casesOn n false mask, by simpa [executeSelected] using hmask⟩
  | cons_cons t h ih =>
    obtain ⟨mask, hmask⟩ := ih (p t q)
    exact ⟨fun n => Nat.casesOn n true mask, by
      simpa [executeSelected, ha, eval_cons, Equiv.Perm.mul_apply] using hmask⟩

private theorem select_cell {m : ℕ} (scramble : List (Move m)) (i j : Fin m) :
    ∃ mask : ℕ → Bool,
      executeSelected (DiscreteNetwork.templates.attach.map (stage (m := m))) mask
        ((fullCenterGrid m).cell (execute scramble solved) i j) = orbitTarget := by
  let q := faceIndex ∘ orbitColor i.succ j.succ (execute scramble solved)
  obtain ⟨p, hp⟩ := orbitColor_reordered i.succ j.succ scramble
  have hq : Reorders orbitTarget q := by
    refine ⟨p, ?_⟩
    dsimp [q]
    rw [hp, ← labeled_solved_orbit i.succ j.succ]
    rfl
  let f (t : StageTemplate) : Equiv.Perm (Fin 24 → Color) := eval colorSwap t.swaps
  have hnet : colorNetwork (C := Color) (DiscreteNetwork.templates.map StageTemplate.swaps) =
      DiscreteNetwork.templates.attach.map (f ∘ Subtype.val) := by
    rw [← List.map_map, List.attach_map_subtype_val]
    exact List.map_map
  obtain ⟨sub, hsub, hgoal⟩ := DiscreteNetwork.sorts q hq
  rw [hnet] at hsub
  obtain ⟨selected, hselected, rfl⟩ := List.sublist_map_iff.mp hsub
  obtain ⟨mask, hmask⟩ := selections (stage (m := m)) (f ∘ Subtype.val)
    (fun t => by
      funext c
      exact (colorSwap_word t.val.swaps c).symm) hselected q
  exact ⟨mask, hmask.trans hgoal⟩

noncomputable def plan {m : ℕ} :
    List {t : StageTemplate // t ∈ DiscreteNetwork.templates} → (ℕ → Fin m → Fin m → Bool) → List (Move m)
  | [], _ => []
  | t :: ts, hit => stageWord t.val.word (hit 0) ++ plan ts (fun k => hit (k + 1))

theorem plan_length {m : ℕ} (ts : List {t : StageTemplate // t ∈ DiscreteNetwork.templates})
    (hit : ℕ → Fin m → Fin m → Bool) :
    (plan ts hit).length ≤ (ts.map (fun t => stageCost m t.val.word)).sum := by
  induction ts generalizing hit with
  | nil => rfl
  | cons t ts ih =>
    rw [plan, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (stageWord_length t.val.word (hit 0)) (ih _)

theorem execute_plan {m : ℕ} (ts : List {t : StageTemplate // t ∈ DiscreteNetwork.templates})
    (hit : ℕ → Fin m → Fin m → Bool) (q : State m) (i j : Fin m) :
    (fullCenterGrid m).cell (execute (plan ts hit) q) i j =
      executeSelected (ts.map (stage (m := m))) (fun k => hit k i j) ((fullCenterGrid m).cell q i j) := by
  have hcat (a b : List (Move m)) (q' : State m) :
      execute (a ++ b) q' = execute b (execute a q') := (fullCenterGrid m).execute_append a b q'
  induction ts generalizing hit q with
  | nil => rfl
  | cons t ts ih =>
    simp only [plan, hcat, ih, stageWord_action t.val t.property, List.map_cons, executeSelected]
    cases hit 0 i j <;> rfl

theorem plan_fixed {m : ℕ} (ts : List {t : StageTemplate // t ∈ DiscreteNetwork.templates})
    (hit : ℕ → Fin m → Fin m → Bool) (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s)
    (hdiag : ∀ k : Fin 24, speffz i.succ i.succ k ≠ s) :
    eval permutation (plan ts hit) s = s := by
  induction ts generalizing hit with
  | nil => rfl
  | cons t ts ih =>
    rw [plan, eval_append, Equiv.Perm.mul_apply, stageWord_fixed t.val t.property _ i s hs hdiag, ih]

/-- The supplement's certified schedule sorts every center orbit for the
computed move budget. It preserves every wing and corner. -/
theorem solve_centers {m : ℕ} (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ centerCost m ∧
      (∀ (i j : Fin m) (k : Fin 24),
        execute word (execute scramble solved) (speffz i.succ j.succ k) = solved (speffz i.succ j.succ k)) ∧
      ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s → (∀ k, speffz i.succ i.succ k ≠ s) →
        eval permutation word s = s := by
  classical
  let ts := DiscreteNetwork.templates.attach
  let q := execute scramble solved
  choose masks hmask using select_cell scramble
  let hit := fun t i j => masks i j t
  refine ⟨plan ts hit, ?_, ?_, fun i s hs hdiag => plan_fixed ts hit i s hs hdiag⟩
  · have h := plan_length ts hit
    unfold ts at h
    change _ ≤ (DiscreteNetwork.templates.attach.map
      ((fun t : StageTemplate => stageCost m t.word) ∘ Subtype.val)).sum at h
    rw [← List.map_map, List.attach_map_subtype_val] at h
    unfold centerCost
    rw [← stageWords_eq, List.map_map]
    exact h
  · intro i j k
    have h := execute_plan ts hit q i j
    rw [hmask i j] at h
    apply faceIndex_injective
    exact (congrFun h k).trans (congrFun (labeled_solved_orbit i.succ j.succ) k).symm

end Rubik.Cube.CompactCenter
