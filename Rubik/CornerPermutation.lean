module

public import Rubik.CornerOrientation
import Rubik.NetworkMoveBall
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! Pack the eight corner labels into three bits per position. -/

@[expose] public section

namespace Rubik.Cube

open Equiv Equiv.Perm Network

def cornerCell : Fin 8 × Fin 3 ≃ Fin 24 := finProdFinEquiv

def markerWire (i : Fin 8) : Fin 24 := cornerCell (i, 0)

theorem markerWire_mem (i : Fin 8) : markerWire i ∈ cornerMarkers := by
  apply (cornerMarkers_mem _).mpr
  change (0 + 3 * i.val) % 3 = 0
  omega

theorem exists_markerWire {wire : Fin 24} (hw : wire ∈ cornerMarkers) :
    ∃ i : Fin 8, markerWire i = wire := by
  obtain ⟨⟨i, j⟩, rfl⟩ := cornerCell.surjective wire
  have hj := (cornerMarkers_mem _).mp hw
  change (j.val + 3 * i.val) % 3 = 0 at hj
  have ht := j.isLt
  have : j = 0 := Fin.ext (by omega)
  subst j
  exact ⟨i, rfl⟩

noncomputable def markerEquiv : Fin 8 ≃ {i // i ∈ cornerMarkers} :=
  Equiv.ofBijective (fun i => ⟨markerWire i, markerWire_mem i⟩) (by
    constructor
    · intro i j h
      exact congrArg Prod.fst (cornerCell.injective (congrArg Subtype.val h))
    · intro ⟨wire, hw⟩
      obtain ⟨i, rfl⟩ := exists_markerWire hw
      exact ⟨i, rfl⟩)

noncomputable def markerPermutation (p : Perm (Fin 24)) (hp : ∀ i, p i ∈ cornerMarkers ↔ i ∈ cornerMarkers) :
    Perm (Fin 8) :=
  markerEquiv.trans ((p.subtypeEquiv (fun i => (hp i).symm)).trans markerEquiv.symm)

theorem markerPermutation_apply (p : Perm (Fin 24)) (hp : ∀ i, p i ∈ cornerMarkers ↔ i ∈ cornerMarkers)
    (i : Fin 8) : markerWire (markerPermutation p hp i) = p (markerWire i) := by
  let e := p.subtypeEquiv (fun i => (hp i).symm)
  exact congrArg Subtype.val (markerEquiv.apply_symm_apply (e (markerEquiv i)))

def pieceWirePerm (p : Perm (Fin 8)) : Perm (Fin 24) :=
  cornerCell.symm.trans ((p.prodCongr (.refl (Fin 3))).trans cornerCell)

theorem pieceWirePerm_apply (p : Perm (Fin 8)) (i : Fin 8) (j : Fin 3) :
    pieceWirePerm p (cornerCell (i, j)) = cornerCell (p i, j) := by
  change cornerCell ((p.prodCongr (.refl (Fin 3))) (cornerCell.symm (cornerCell (i, j)))) = _
  rw [cornerCell.symm_apply_apply]
  rfl

theorem pieceWirePerm_symm_apply (p : Perm (Fin 8)) (i : Fin 8) (j : Fin 3) :
    (pieceWirePerm p).symm (cornerCell (i, j)) = cornerCell (p.symm i, j) := by
  apply (Equiv.symm_apply_eq _).mpr
  rw [pieceWirePerm_apply, Equiv.apply_symm_apply]

theorem pieceWirePerm_one : pieceWirePerm 1 = 1 := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := cornerCell.surjective k
  rw [pieceWirePerm_apply]
  rfl

theorem pieceWirePerm_mul (p q : Perm (Fin 8)) : pieceWirePerm (p * q) = pieceWirePerm p * pieceWirePerm q := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := cornerCell.surjective k
  simp only [Equiv.Perm.mul_apply, pieceWirePerm_apply]

def labelRoot : BitVec 24 := pack fun i => (i.val / 3).testBit (i.val % 3)

theorem labelRoot_bit (i : Fin 8) (j : Fin 3) :
    labelRoot.getLsbD (cornerCell (i, j)).val = i.val.testBit j.val := by
  unfold labelRoot
  rw [getLsbD_pack]
  change ((j.val + 3 * i.val) / 3).testBit ((j.val + 3 * i.val) % 3) = _
  have hj := j.isLt
  rw [show (j.val + 3 * i.val) / 3 = i.val by omega,
    show (j.val + 3 * i.val) % 3 = j.val by omega]

def cornerLabels (p : Perm (Fin 8)) : BitVec 24 := cornerOrient (pieceWirePerm p) labelRoot

theorem cornerLabels_injective : Function.Injective cornerLabels := by
  intro p q h
  have hinv : p.symm = q.symm := by
    apply Equiv.ext
    intro i
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 3
    · let digit : Fin 3 := ⟨j, hj⟩
      have he := congrArg (fun bits : BitVec 24 => bits.getLsbD (cornerCell (i, digit)).val) h
      simp only [cornerLabels, cornerOrient, getLsbD_pack, pieceWirePerm_symm_apply, labelRoot_bit] at he
      exact he
    · have hpow : 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
      rw [Nat.testBit_lt_two_pow ((p.symm i).isLt.trans_le hpow),
        Nat.testBit_lt_two_pow ((q.symm i).isLt.trans_le hpow)]
  exact congrArg Equiv.symm hinv

private theorem cellSwap_apply (a b i : Fin 8) (offset j : Fin 3) :
    swap (cornerCell (a, offset)) (cornerCell (b, offset)) (cornerCell (i, j)) =
      cornerCell ((if j = offset then swap a b i else i), j) := by
  by_cases hj : j = offset
  · subst j
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [Equiv.swap_apply_def, cornerCell.injective.eq_iff, ha, hb]
  · rw [ite_eq_right hj, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hj (congrArg Prod.snd (cornerCell.injective h))
    · exact fun h => hj (congrArg Prod.snd (cornerCell.injective h))

def pieceSwapStage (a b : Fin 8) : List (Fin 24 × Fin 24) :=
  [(cornerCell (a, 0), cornerCell (b, 0)),
    (cornerCell (a, 1), cornerCell (b, 1)), (cornerCell (a, 2), cornerCell (b, 2))]

theorem pieceSwapStage_eq (a b : Fin 8) : wirePermutation (pieceSwapStage a b) = pieceWirePerm (swap a b) := by
  apply Equiv.ext
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := cornerCell.surjective k
  simp only [wirePermutation, pieceSwapStage, eval_cons, eval_nil, one_mul, Equiv.Perm.mul_apply,
    cellSwap_apply, pieceWirePerm_apply]
  fin_cases j <;> simp

def liftPieceStage (stage : List (Fin 8 × Fin 8)) : List (Fin 24 × Fin 24) :=
  stage.flatMap fun t => pieceSwapStage t.1 t.2

theorem liftPieceStage_eq (stage : List (Fin 8 × Fin 8)) :
    wirePermutation (liftPieceStage stage) = pieceWirePerm (wirePermutation stage) := by
  induction stage with
  | nil => rw [show wirePermutation (liftPieceStage []) = 1 from rfl,
      show wirePermutation ([] : List (Fin 8 × Fin 8)) = 1 from rfl, pieceWirePerm_one]
  | cons t rest ih =>
    change eval (fun pair => swap pair.1 pair.2) (pieceSwapStage t.1 t.2 ++ liftPieceStage rest) =
      pieceWirePerm (eval (fun pair => swap pair.1 pair.2) (t :: rest))
    rw [eval_append, eval_cons, pieceWirePerm_mul]
    exact congrArg₂ (· * ·) ih (pieceSwapStage_eq t.1 t.2)

/- Each entry gives a face turn and its action on the eight oriented markers. -/
def cornerPermutationMoves : Vector (Fin 18 × List (Fin 8 × Fin 8)) 10 := #v[
  (1, [(0, 3), (1, 2)]),
  (4, [(4, 7), (5, 6)]),
  (6, [(0, 1), (0, 5), (4, 0)]),
  (7, [(0, 5), (1, 4)]),
  (8, [(0, 4), (1, 0), (1, 5)]),
  (9, [(2, 3), (2, 7), (6, 2)]),
  (10, [(2, 7), (3, 6)]),
  (11, [(2, 6), (3, 2), (3, 7)]),
  (13, [(0, 6), (2, 4)]),
  (16, [(1, 7), (3, 5)])
]

set_option maxRecDepth 8192 in
theorem cornerPermutationMove_eq (i : Fin 10) (k : Fin 8) :
    cornerTurn (cornerMoveAt (cornerPermutationMoves[i.val]).1) (markerWire k) =
      markerWire (wirePermutation (cornerPermutationMoves[i.val]).2 k) := by
  have h (j : Fin 10) : (List.finRange 8).all (fun a =>
      packedCornerMove (cornerPermutationMoves[j.val]).1 (markerWire a) ==
        markerWire (wirePermutation (cornerPermutationMoves[j.val]).2 a)) = true := by
    fin_cases j <;> decide +kernel
  rw [← packedCornerMove_eq]
  exact beq_iff_eq.mp (List.all_eq_true.mp (h i) k (List.mem_finRange k))

private def permutationAlphabet : List (List (Fin 24 × Fin 24)) :=
  (List.finRange 10).map fun i => liftPieceStage (cornerPermutationMoves[i.val]).2

private def swapAlphabet : List (List (Fin 24 × Fin 24)) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b =>
    if a < b then [pieceSwapStage a b] else []

private def permutationBall : Nat := moveBallBitmap permutationAlphabet labelRoot 13

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem permutationBall_closed : bitmapStepUnion swapAlphabet permutationBall = permutationBall := by
  decide +kernel

private theorem permutationBall_mul_swap_ordered (a b : Fin 8) (hab : a < b) (p : Perm (Fin 8))
    (hp : permutationBall.testBit (cornerLabels p).toNat = true) :
    permutationBall.testBit (cornerLabels (swap a b * p)).toNat = true := by
  have hm : pieceSwapStage a b ∈ swapAlphabet := by
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
      List.mem_flatMap.mpr ⟨b, List.mem_finRange b, by simp [hab]⟩⟩
  apply bitmapStepUnion_closed swapAlphabet permutationBall_closed hm
  rw [← cornerOrient_swaps, pieceSwapStage_eq, cornerLabels, ← cornerOrient_mul,
    ← pieceWirePerm_mul, ← mul_assoc, swap_mul_self, one_mul]
  exact hp

private theorem permutationBall_all (p : Perm (Fin 8)) :
    permutationBall.testBit (cornerLabels p).toNat = true := by
  induction p using Equiv.Perm.swap_induction_on with
  | one =>
    simp only [cornerLabels, pieceWirePerm_one, cornerOrient_one]
    exact (moveBallBitmap_testBit _ _ _ _).mpr ⟨[], by simp, by decide, rfl⟩
  | swap_mul p a b hab ih =>
    rcases lt_or_gt_of_ne hab with h | h
    · exact permutationBall_mul_swap_ordered a b h p ih
    · rw [swap_comm a b]
      exact permutationBall_mul_swap_ordered b a h p ih

private theorem liftPermutationPath (path : List (List (Fin 24 × Fin 24)))
    (hp : ∀ stage ∈ path, stage ∈ permutationAlphabet) :
    ∃ (w : List (Move 0)) (p : Perm (Fin 8)), w.length = path.length ∧
      (∀ k, eval cornerTurn w (markerWire k) = markerWire (p k)) ∧
      ∀ s, eval (eval bitSwap) path s = cornerOrient (pieceWirePerm p) s := by
  induction path with
  | nil =>
    exact ⟨[], 1, rfl, fun _ => rfl, fun s => by
      simp only [eval_nil, one_apply, pieceWirePerm_one, cornerOrient_one]⟩
  | cons stage path ih =>
    have hs : stage ∈ (List.finRange 10).map fun i => liftPieceStage (cornerPermutationMoves[i.val]).2 :=
      hp stage List.mem_cons_self
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨w, p, hlen, hw, he⟩ := ih (fun s hs => hp s (List.mem_cons_of_mem _ hs))
    let entry := cornerPermutationMoves[i.val]
    refine ⟨cornerMoveAt entry.1 :: w, p * wirePermutation entry.2,
      by simp only [List.length_cons, hlen], fun k => ?_, fun s => ?_⟩
    · simp only [eval_cons, Equiv.Perm.mul_apply, entry, cornerPermutationMove_eq, hw]
    · simp only [eval_cons, Equiv.Perm.mul_apply, he, pieceWirePerm_mul, cornerOrient_mul,
        entry, ← liftPieceStage_eq, cornerOrient_swaps]

theorem cornerPermutation_fix (p : Perm (Fin 24)) (hp : ∀ i, p i ∈ cornerMarkers ↔ i ∈ cornerMarkers) :
    ∃ u : List (Move 0), u.length ≤ 13 ∧ ∀ i ∈ cornerMarkers, eval cornerTurn u (p i) = i := by
  let q := markerPermutation p hp
  obtain ⟨path, hpath, hlen, hsolve⟩ := (moveBallBitmap_testBit _ _ _ _).mp (permutationBall_all q)
  obtain ⟨u, r, hu, hmarker, hpacked⟩ := liftPermutationPath path hpath
  have he : cornerLabels (r * q) = cornerLabels 1 := by
    simpa only [hpacked, cornerLabels, pieceWirePerm_mul, cornerOrient_mul,
      pieceWirePerm_one, cornerOrient_one] using hsolve
  have hidentity := cornerLabels_injective he
  refine ⟨u, hu.le.trans hlen, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ := exists_markerWire hi
  rw [← markerPermutation_apply p hp k, hmarker (markerPermutation p hp k)]
  exact congrArg (fun s : Perm (Fin 8) => markerWire (s k)) hidentity

end Rubik.Cube
