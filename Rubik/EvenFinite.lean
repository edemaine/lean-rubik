module

public import Rubik.DiagonalCycles
public import Rubik.CenterQuadratic
public import Rubik.CornerSolve
public import Rubik.Solver61
public meta import Rubik.DiagonalCycleData
public meta import Rubik.WingAlgorithms
import Mathlib.Tactic

/-! Assemble finite even-cube bounds from the physical subroutines. -/

@[expose] public section

namespace Rubik.Cube

/-- The greedy center solve applies to diagonal orbits as well. -/
theorem greedy_diagonal_orbit {m : ℕ} (hm : 0 < m) {d : Fin (m + 1)} (hd : d ≠ 0)
    (scramble : List (Move m)) :
    ∃ w : List (Move m), w.length ≤ 144 ∧
      orbitColor d d (execute w (execute scramble solved)) = orbitColor d d solved ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d d k ≠ s) → eval permutation w s = s :=
  greedy_center_orbit_of (fun _ => usable_diagonal_perm hm hd) scramble

/-- Solve all diagonal centers, with no change to any other sticker. -/
theorem solve_diagonal_centers {m : ℕ} (hm : 0 < m) (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 144 * m ∧
      (∀ (i : Fin m) (k : Fin 24),
        execute word (execute scramble solved) (speffz i.succ i.succ k) =
          solved (speffz i.succ i.succ k)) ∧
      ∀ s : Sticker m, (∀ (i : Fin m) (k : Fin 24), speffz i.succ i.succ k ≠ s) →
        eval permutation word s = s := by
  classical
  choose words hlen hsolve hfix using fun i : Fin m =>
    greedy_diagonal_orbit hm (Fin.succ_ne_zero i) scramble
  let main := (List.finRange m).flatMap words
  refine ⟨main, ?_, ?_, ?_⟩
  · have h : (((List.finRange m).map fun i => (words i).length).sum) ≤
        ((List.finRange m).map fun i => (words i).length).length • (144 : ℕ) := by
      apply List.sum_le_length_nsmul
      intro n hn
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      exact hlen i
    simpa [main, List.length_flatMap, nsmul_eq_mul, Nat.mul_comm] using h
  · intro i k
    let S (s : Sticker m) := ∃ l : Fin 24, speffz i.succ i.succ l = s
    have hclosed (s : Sticker m) (hs : S s) : S (eval permutation (words i) s) := by
      obtain ⟨l, rfl⟩ := hs
      obtain ⟨j, hj⟩ := word_preserves_orbit i.succ i.succ (words i) l
      exact ⟨j, hj.symm⟩
    have haway (j : Fin m) (hj : j ≠ i) (s : Sticker m) (hs : S s) :
        eval permutation (words j) s = s := by
      obtain ⟨l, rfl⟩ := hs
      apply hfix j
      intro r hr
      exact hj (Fin.succ_injective _ (speffz_eq_parameters hr).1)
    let s := speffz i.succ i.succ k
    let u := (eval permutation (words i)).symm s
    obtain ⟨l, hl⟩ := word_preserves_orbit i.succ i.succ (undo inverse (words i)) k
    rw [eval_undo _ _ inverse_perm] at hl
    have he := eval_flatMap_on words (List.finRange m) S i (List.nodup_finRange m) hclosed
      (fun j _ hj => haway j hj) u ⟨l, hl.symm⟩
    rw [ite_eq_left (List.mem_finRange i)] at he
    have hu : (eval permutation main).symm s = u :=
      (Equiv.symm_apply_eq _).mpr (he.trans ((eval permutation (words i)).apply_symm_apply s)).symm
    change execute scramble solved ((eval permutation main).symm s) = solved s
    rw [hu]
    exact congrFun (hsolve i) k
  · intro s hs
    unfold main
    induction List.finRange m with
    | nil => rfl
    | cons i indices ih =>
      rw [List.flatMap_cons, eval_append, Equiv.Perm.mul_apply, hfix i s (hs i), ih]

def interiorCount {m : ℕ} (s : Sticker m) : ℕ :=
  (([Axis.x, .y, .z] : List Axis).filter fun a => (coordinate a s.val.1).1 != 0).length

private theorem interiorCount_lift {m : ℕ} {d : Fin (m + 1)} (hd : d ≠ 0) (s : Sticker 1) :
    interiorCount (liftOne d s) = interiorCount s := by
  have hc (a : Axis) :
      ((coordinate a (liftOne d s).val.1).1 != 0) = ((coordinate a s.val.1).1 != 0) := by
    change ((coordinate a (mapPosition (untagDepth d) s.val.1)).1 != 0) = _
    rw [coordinate_mapPosition]
    change (untagDepth d ((coordinate a s.val.1).1) != 0) = _
    generalize (coordinate a s.val.1).1 = k
    fin_cases k <;> simp [untagDepth, hd]
  simp [interiorCount, hc]

private theorem reference_classes (s : Sticker 1) :
    ((coordinate .x s.val.1).1 = 0 ∧ (coordinate .y s.val.1).1 = 0 ∧
        (coordinate .z s.val.1).1 = 0) ∨
      (∃ (k : Fin 24) (b : Bool), wingSticker 1 (wingWire k) b = s) ∨
      ∃ k : Fin 24, diagonalWire k = s := by
  rcases s with ⟨⟨⟨⟨dx, x⟩, ⟨dy, y⟩, ⟨dz, z⟩⟩, a, side⟩, hs⟩
  cases a with
  | x =>
    change (dx, x) = (0, side) at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    fin_cases dy <;> fin_cases dz <;> cases x <;> cases y <;> cases z <;> cases hs <;> decide +kernel
  | y =>
    change (dy, y) = (0, side) at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    fin_cases dx <;> fin_cases dz <;> cases x <;> cases y <;> cases z <;> cases hs <;> decide +kernel
  | z =>
    change (dz, z) = (0, side) at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    fin_cases dx <;> fin_cases dy <;> cases x <;> cases y <;> cases z <;> cases hs <;> decide +kernel

private theorem reference_counts :
    (∀ (k : Fin 24) (b : Bool), interiorCount (wingSticker (m := 1) 1 (wingWire k) b) = 1) ∧
      ∀ k : Fin 24, interiorCount (diagonalWire k) = 2 := by
  constructor
  · intro k b
    fin_cases k <;> cases b <;> decide +kernel
  · intro k
    fin_cases k <;> decide +kernel

theorem even_exceptional_classes {m : ℕ} (i : Fin m) (s : Sticker m) (hs : OneDepth i.succ s) :
    DepthsIn (· = 0) s ∨ (∃ (k : Fin 24) (b : Bool), wingSticker i.succ (wingWire k) b = s) ∨
      ∃ k : Fin 24, speffz i.succ i.succ k = s := by
  obtain ⟨ref, rfl⟩ := liftOne_surjective_on i.succ s hs
  rcases reference_classes ref with h | ⟨k,b,rfl⟩ | ⟨k,rfl⟩
  · left
    intro a
    change (coordinate a (mapPosition (untagDepth i.succ) ref.val.1)).1 = 0
    rw [coordinate_mapPosition]
    change untagDepth i.succ ((coordinate a ref.val.1).1) = 0
    cases a <;> simp [h.1, h.2.1, h.2.2, untagDepth]
  · exact Or.inr (Or.inl ⟨k, b, (liftOne_wingSticker i.succ (wingWire k) b).symm⟩)
  · exact Or.inr (Or.inr ⟨k, (liftOne_diagonalWire i.succ k).symm⟩)

theorem corner_interiorCount {m : ℕ} (s : Sticker m) (h : DepthsIn (· = 0) s) :
    interiorCount s = 0 := by
  have hx : (coordinate .x s.val.1).1 = 0 := h .x
  have hy : (coordinate .y s.val.1).1 = 0 := h .y
  have hz : (coordinate .z s.val.1).1 = 0 := h .z
  simp [interiorCount, hx, hy, hz]

theorem diagonal_interiorCount {m : ℕ} (i : Fin m) (k : Fin 24) :
    interiorCount (speffz i.succ i.succ k) = 2 := by
  rw [← liftOne_diagonalWire, interiorCount_lift (Fin.succ_ne_zero i)]
  exact reference_counts.2 k

theorem wing_interiorCount {m : ℕ} (i : Fin m) (k : Fin 24) (b : Bool) :
    interiorCount (wingSticker i.succ (wingWire k) b) = 1 := by
  rw [← liftOne_wingSticker, interiorCount_lift (Fin.succ_ne_zero i)]
  exact reference_counts.1 k b

private theorem execute_append_cube {m : ℕ} (a b : List (Move m)) (q : State m) :
    execute (a ++ b) q = execute b (execute a q) :=
  (centerGrid m faceIndex).execute_append a b q

/-- Efficient moves for all stickers outside the off-diagonal center grid. -/
theorem solve_even_exceptional {m : ℕ} (hm : 0 < m) (scramble : List (Move m)) :
    ∃ word : List (Move m), word.length ≤ 19 + m + wingCycleBudget m + 144 * m ∧
      ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s →
        execute word (execute scramble solved) s = solved s := by
  obtain ⟨pre, hpre, hwings, hcorners⟩ := solve_wings_and_corners scramble
  obtain ⟨diag, hdiag, hcenters, hfix⟩ := solve_diagonal_centers hm (scramble ++ pre)
  refine ⟨pre ++ diag, by simpa only [List.length_append] using Nat.add_le_add hpre hdiag, ?_⟩
  intro i s hs
  rw [execute_append_cube, ← execute_append_cube scramble pre]
  rcases even_exceptional_classes i s hs with hc | ⟨k,b,rfl⟩ | ⟨k,rfl⟩
  · have hzero := corner_interiorCount s hc
    rw [execute_of_fixed _ _ _ (hfix s (by
      intro j k h
      rw [← h, diagonal_interiorCount] at hzero
      contradiction)), execute_append_cube]
    exact hcorners s hc
  · rw [execute_of_fixed _ _ _ (hfix _ (by
      intro j r h
      have he := congrArg interiorCount h
      rw [diagonal_interiorCount, wing_interiorCount] at he
      contradiction)), execute_append_cube]
    exact hwings i k b
  · exact hcenters i k

/-- Combine the finite exceptional-piece budgets and the permnet61 center
budget at any positive strip width. -/
theorem even_cube_finite {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (scramble : List (Move m)) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      word.length ≤ 19 + m + wingCycleBudget m + 144 * m +
        61 * ((m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)) := by
  obtain ⟨pre, hpre, hsolve⟩ := solve_even_exceptional hm scramble
  let q := execute (scramble ++ pre) solved
  let main := permnet61Plan w q
  refine ⟨pre ++ main, ?_, by
    simpa only [List.length_append] using Nat.add_le_add hpre (permnet61Plan_length hw q)⟩
  change execute (pre ++ main) (execute scramble solved) = solved
  rw [execute_append_cube, ← execute_append_cube scramble pre]
  funext s
  have hmain := permnet61Plan_correct (w := w) (scramble ++ pre) s
  rcases sticker_covered hm s with ⟨i, hi⟩ | hs
  · exact (hmain.1 ⟨i, hi⟩).trans (by
      rw [execute_append_cube]
      exact hsolve i s hi)
  · exact hmain.2 hs

/-- The separate-orbit solve uses 144 turns per center orbit, with the
paper's wing contribution and a 19-turn corner contribution. -/
theorem even_cube_quadratic_finite {m : ℕ} (hm : 0 < m) (scramble : List (Move m)) :
    ∃ word : List (Move m), Solves word (execute scramble solved) ∧
      word.length ≤ 19 + m + wingCycleBudget m + 144 * m ^ 2 := by
  obtain ⟨pre, hpre, hsol⟩ := solve_even_exceptional hm scramble
  obtain ⟨word, hs, hlen⟩ := even_cube_quadratic_with hm scramble pre hsol
  refine ⟨word, hs, hlen.trans ?_⟩
  have hm' : m ≤ m * m := Nat.le_mul_of_pos_right _ hm
  rw [pow_two]
  omega

end Rubik.Cube
