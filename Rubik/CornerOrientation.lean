module

public import Rubik.CornerMoves
public import Rubik.NetworkCompose
import Rubik.NetworkMoveBall
import Mathlib.Tactic

/-! A packed six-turn certificate for the corner orientation phase. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm Network

def cornerOrient (p : Perm (Fin 24)) (s : BitVec 24) : BitVec 24 :=
  pack fun k => s.getLsbD (p.symm k).val

def cornerMarkerMask : BitVec 24 := pack fun k => k.val % 3 == 0

def cornerOrientStep (t : Move 0) : BitVec 24 → BitVec 24 :=
  cornerOrient (cornerTurn t)

theorem cornerOrient_one (s : BitVec 24) : cornerOrient 1 s = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (cornerOrient 1 s).getLsbD (⟨i, hi⟩ : Fin 24).val = _
  unfold cornerOrient
  rw [getLsbD_pack]
  rfl

theorem cornerOrient_mul (p q : Perm (Fin 24)) (s : BitVec 24) :
    cornerOrient (p * q) s = cornerOrient p (cornerOrient q s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (cornerOrient (p * q) s).getLsbD (⟨i, hi⟩ : Fin 24).val =
    (cornerOrient p (cornerOrient q s)).getLsbD (⟨i, hi⟩ : Fin 24).val
  unfold cornerOrient
  rw [getLsbD_pack, getLsbD_pack, getLsbD_pack]
  rfl

theorem cornerTurn_inverse (t : Move 0) : cornerTurn (inverse t) = (cornerTurn t)⁻¹ := by
  apply Equiv.ext
  intro k
  change cornerTurn (inverse t) k = (cornerTurn t).symm k
  symm
  apply (Equiv.symm_apply_eq (cornerTurn t)).mpr
  symm
  apply cornerWires.injective
  rw [cornerTurn_action, cornerTurn_action, inverse_perm]
  exact (permutation t).apply_symm_apply _


/-- Wire swaps in execution order for each corner move. -/
def cornerMoveSwaps : Vector (List (Fin 24 × Fin 24)) 18 := #v[
  [(0, 7), (1, 8), (2, 6), (3, 2), (4, 0), (5, 1), (3, 11), (4, 9), (5, 10)],
  [(0, 9), (1, 10), (2, 11), (3, 6), (4, 7), (5, 8)],
  [(0, 4), (1, 5), (2, 3), (2, 11), (0, 9), (1, 10), (6, 2), (7, 0), (8, 1)],
  [(12, 20), (13, 18), (14, 19), (15, 13), (16, 14), (17, 12), (15, 22), (16, 23), (17, 21)],
  [(12, 21), (13, 22), (14, 23), (15, 18), (16, 19), (17, 20)],
  [(12, 17), (13, 15), (14, 16), (13, 22), (14, 23), (12, 21), (18, 13), (19, 14), (20, 12)],
  [(0, 3), (1, 4), (2, 5), (0, 15), (1, 16), (2, 17), (12, 0), (13, 1), (14, 2)],
  [(0, 15), (1, 16), (2, 17), (3, 12), (4, 13), (5, 14)],
  [(0, 12), (1, 13), (2, 14), (3, 0), (4, 1), (5, 2), (3, 15), (4, 16), (5, 17)],
  [(6, 9), (7, 10), (8, 11), (6, 21), (7, 22), (8, 23), (18, 6), (19, 7), (20, 8)],
  [(6, 21), (7, 22), (8, 23), (9, 18), (10, 19), (11, 20)],
  [(6, 18), (7, 19), (8, 20), (9, 6), (10, 7), (11, 8), (9, 21), (10, 22), (11, 23)],
  [(0, 14), (1, 12), (2, 13), (6, 1), (7, 2), (8, 0), (6, 19), (7, 20), (8, 18)],
  [(0, 18), (1, 19), (2, 20), (6, 12), (7, 13), (8, 14)],
  [(0, 8), (1, 6), (2, 7), (1, 19), (2, 20), (0, 18), (12, 1), (13, 2), (14, 0)],
  [(3, 16), (4, 17), (5, 15), (9, 5), (10, 3), (11, 4), (9, 23), (10, 21), (11, 22)],
  [(3, 21), (4, 22), (5, 23), (9, 15), (10, 16), (11, 17)],
  [(3, 10), (4, 11), (5, 9), (5, 23), (3, 21), (4, 22), (15, 5), (16, 3), (17, 4)]
]

set_option maxRecDepth 8192 in
theorem cornerMoveSwaps_eq (i : Fin 18) :
    wirePermutation cornerMoveSwaps[i.val] = cornerTurn (cornerMoveAt i) := by
  have h (j : Fin 18) : (List.finRange 24).all (fun k =>
      wirePermutation cornerMoveSwaps[j.val] k == packedCornerMove j k) = true := by
    fin_cases j <;> decide +kernel
  apply Equiv.ext
  intro k
  rw [← packedCornerMove_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp (h i) k (List.mem_finRange k))

theorem cornerOrient_swaps (stage : List (Fin 24 × Fin 24)) (s : BitVec 24) :
    cornerOrient (wirePermutation stage) s = eval bitSwap stage s := by
  have hp : pack (fun k : Fin 24 => s.getLsbD k.val) = s := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    exact getLsbD_pack _ ⟨k, hk⟩
  simpa only [cornerOrient, colorSwap_word, Function.comp_def, id_eq, hp] using
    (packing_commutes id stage (fun k => s.getLsbD k.val))

private def swapAlphabet : List (List (Fin 24 × Fin 24)) :=
  (List.finRange 18).map fun i => cornerMoveSwaps[i.val]

private def orientationBall : Nat := moveBallBitmap swapAlphabet cornerMarkerMask 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem orientationBall_closed : bitmapStepUnion swapAlphabet orientationBall = orientationBall := by
  decide +kernel

private theorem orientationBall_step (t : Move 0) (s : BitVec 24)
    (hs : orientationBall.testBit s.toNat = true) :
    orientationBall.testBit (cornerOrientStep t s).toNat = true := by
  obtain ⟨i, hi⟩ := cornerMoveAt_surjective (inverse t)
  apply bitmapStepUnion_closed swapAlphabet orientationBall_closed
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩ : cornerMoveSwaps[i.val] ∈ swapAlphabet)
  rw [← cornerOrient_swaps, cornerMoveSwaps_eq, hi, cornerOrientStep, ← cornerOrient_mul,
    cornerTurn_inverse, inv_mul_cancel, cornerOrient_one]
  exact hs

private theorem orientationBall_word (w : List (Move 0)) (s : BitVec 24)
    (hs : orientationBall.testBit s.toNat = true) :
    orientationBall.testBit (cornerOrient (eval cornerTurn w) s).toNat = true := by
  induction w generalizing s with
  | nil => simpa only [eval_nil, cornerOrient_one] using hs
  | cons t w ih =>
    rw [eval_cons, cornerOrient_mul]
    exact ih _ (orientationBall_step t s hs)

private theorem liftSwapPath (path : List (List (Fin 24 × Fin 24)))
    (hp : ∀ stage ∈ path, stage ∈ swapAlphabet) :
    ∃ w : List (Move 0), w.length = path.length ∧
      ∀ s, cornerOrient (eval cornerTurn w) s = eval (eval bitSwap) path s := by
  induction path with
  | nil => exact ⟨[], rfl, fun s => cornerOrient_one s⟩
  | cons stage path ih =>
    have hstage : stage ∈ (List.finRange 18).map fun i => cornerMoveSwaps[i.val] :=
      hp stage List.mem_cons_self
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hstage
    obtain ⟨w, hlen, hw⟩ := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
    refine ⟨cornerMoveAt i :: w, by simp only [List.length_cons, hlen], fun s => ?_⟩
    simp only [eval_cons, cornerOrient_mul, hw, Equiv.Perm.mul_apply,
      ← cornerMoveSwaps_eq i, cornerOrient_swaps]

theorem cornerOrientation_fix (w : List (Move 0)) :
    ∃ u : List (Move 0), u.length ≤ 6 ∧
      cornerOrient (eval cornerTurn (w ++ u)) cornerMarkerMask = cornerMarkerMask := by
  have hroot : orientationBall.testBit cornerMarkerMask.toNat = true :=
    (moveBallBitmap_testBit _ _ _ _).mpr ⟨[], by simp, by decide, rfl⟩
  have hstate := orientationBall_word w _ hroot
  obtain ⟨path, hp, hlen, hsolve⟩ := (moveBallBitmap_testBit _ _ _ _).mp hstate
  obtain ⟨u, hlength, hu⟩ := liftSwapPath path hp
  exact ⟨u, hlength.le.trans hlen, by rw [eval_append, cornerOrient_mul, hu, hsolve]⟩

end Rubik.Cube
