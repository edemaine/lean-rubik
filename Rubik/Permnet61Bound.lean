module

public import Rubik.Physical61Routing
public import Rubik.UniversalAsymptotics
import Mathlib.Tactic

/-! The 30.5 leading upper bound for the physical off-diagonal center orbits. -/

@[expose] public section

namespace Rubik.Cube

open Network Filter

theorem faceIndex_injective : Function.Injective faceIndex := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  cases a <;> cases s <;> cases b <;> cases t <;> simp_all [faceIndex]

theorem labeled_solved_orbit {m : ℕ} (d e : Fin (m + 1)) :
    faceIndex ∘ orbitColor d e solved = orbitTarget := by
  funext i
  fin_cases i <;> rfl

theorem templateFacts (t : StageTemplate) (ht : t ∈ physical61Templates) :
    t.word.countP (fun s => s.2.1.1 == 0) ≤ 30 ∧
    t.word.countP (fun s => s.2.1.1 == 1) ≤ 8 ∧
    t.word.countP (fun s => s.2.1.1 == 2) = 2 ∧
    checkBatch t.word (wirePermutation t.swaps) = true := by
  have h := List.all_eq_true.mp physical61Templates_check t ht
  simp only [StageTemplate.check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  tauto

noncomputable def realize61 (m : ℕ) (t : {t : StageTemplate // t ∈ physical61Templates}) :
    RectangleStage (centerGrid m faceIndex) :=
  certifiedRectangleStage m faceIndex t.val.word (wirePermutation t.val.swaps)
    (templateFacts t.val t.property).2.2.2

/-- The checked 61-stage schedule as a list of executable slice-turn actions. -/
noncomputable def physical61Stages (m : ℕ) : List (RectangleStage (centerGrid m faceIndex)) :=
  physical61Templates.attach.map (realize61 m)

private theorem physical61Stages_length (m : ℕ) : (physical61Stages m).length = 61 := by
  simp [physical61Stages, physical61Templates_length]

private theorem physical61Stages_cost (m : ℕ) (s : RectangleStage (centerGrid m faceIndex))
    (hs : s ∈ physical61Stages m) :
    s.fixed ≤ 30 ∧ s.rowCost ≤ 8 ∧ s.columnCost ≤ 2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  have ht := templateFacts t.val t.property
  exact ⟨ht.1, ht.2.1, ht.2.2.1.le⟩

theorem realize61_action (m : ℕ) (t : {t : StageTemplate // t ∈ physical61Templates}) :
    (realize61 m t).action = Option.map (fun q => eval (colorSwap (C := Color)) t.val.swaps q) := by
  change Option.map (permute (wirePermutation t.val.swaps)) = _
  congr 1
  funext q
  exact (colorSwap_word t.val.swaps q).symm

private theorem selectPhysical61 (m : ℕ) {selected schedule : List {t : StageTemplate // t ∈ physical61Templates}}
    (h : selected.Sublist schedule) (q : Fin 24 → Color) :
    ∃ mask : ℕ → Bool, RectangleStage.executeSelected (schedule.map (realize61 m)) mask (some q) =
      some (eval id (selected.map fun t => eval colorSwap t.val.swaps) q) := by
  induction h generalizing q with
  | slnil => exact ⟨fun _ => false, rfl⟩
  | cons t h ih =>
    obtain ⟨mask, hmask⟩ := ih q
    refine ⟨fun i => Nat.casesOn i false mask, ?_⟩
    simpa [RectangleStage.executeSelected] using hmask
  | cons_cons t h ih =>
    obtain ⟨mask, hmask⟩ := ih (eval colorSwap t.val.swaps q)
    refine ⟨fun i => Nat.casesOn i true mask, ?_⟩
    simpa [RectangleStage.executeSelected, realize61_action, eval_cons, Equiv.Perm.mul_apply]
      using hmask

theorem selectReordered (m : ℕ) (q : Fin 24 → Color) (hh : Reorders orbitTarget q) :
    ∃ mask : ℕ → Bool, RectangleStage.executeSelected (physical61Stages m) mask (some q) =
      some orbitTarget := by
  have hroute := physical61_sorts q hh
  rw [← physical61Swaps_eq] at hroute
  have hmap : colorNetwork (C := Color) (physical61Templates.map StageTemplate.swaps) =
      physical61Templates.attach.map (fun t => eval colorSwap t.val.swaps) := by
    simp [colorNetwork, List.map_map, Function.comp_def]
  rw [hmap] at hroute
  obtain ⟨sub, hsub, hresult⟩ := hroute
  obtain ⟨selected, hselected, rfl⟩ := List.sublist_map_iff.mp hsub
  obtain ⟨mask, hmask⟩ := selectPhysical61 m hselected q
  refine ⟨mask, ?_⟩
  rw [← hresult]
  exact hmask

theorem stages_select (m : ℕ) (scramble : List (Move m)) (i j : Fin m) :
    ∃ mask : ℕ → Bool, RectangleStage.executeSelected (physical61Stages m) mask
      ((centerGrid m faceIndex).cell (execute scramble solved) i j) =
      (centerGrid m faceIndex).cell solved i j := by
  by_cases h : i = j
  · refine ⟨fun _ => false, ?_⟩
    simp only [centerGrid, h, ite_true]
    generalize physical61Stages m = l
    induction l with
    | nil => rfl
    | cons s l ih => simpa [RectangleStage.executeSelected] using ih
  · obtain ⟨p, hp⟩ := orbitColor_reordered i.succ j.succ scramble
    let q := faceIndex ∘ orbitColor i.succ j.succ (execute scramble solved)
    have hh : Reorders orbitTarget q := by
      refine ⟨p, ?_⟩
      dsimp [q]
      rw [hp, ← labeled_solved_orbit i.succ j.succ]
      rfl
    obtain ⟨mask, hs⟩ := selectReordered m q hh
    refine ⟨mask, ?_⟩
    simp only [centerGrid, h, ite_false, labeled_solved_orbit]
    exact hs

/-- Every scrambled even cube admits a legal slice word of length at most
`(30.5 + ε) * n^2 / lg n` that solves all off-diagonal center stickers,
for sufficiently large even side lengths `n = 2 * (m + 1)`. -/
theorem permnet61_offDiagonal_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m),
        (∀ (i j : Fin m), i ≠ j → orbitColor i.succ j.succ (execute word (execute scramble solved)) =
          orbitColor i.succ j.succ solved) ∧
        (word.length : ℝ) ≤ (61 / 2 + ε) * (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have hbound := RectangleStage.universal_asymptotic (fun m => centerGrid m faceIndex)
    physical61Stages 61 30 8 (fun m => (physical61Stages_length m).le) physical61Stages_cost ε hε
  filter_upwards [hbound] with m hm
  intro scramble
  obtain ⟨word, hsolve, hlength⟩ := hm (execute scramble solved) ((centerGrid m faceIndex).cell solved)
    (stages_select m scramble)
  refine ⟨word, ?_, by simpa using hlength⟩
  intro i j hij
  have heq := hsolve i j
  simp only [centerGrid, hij, ite_false, Option.some.injEq] at heq
  funext k
  exact faceIndex_injective (congrFun heq k)

end Rubik.Cube
