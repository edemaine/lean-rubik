module

public import Rubik.Network
public import Rubik.Greedy
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

/-! Packed masks are projections of arbitrary colorings traveling through the same
wire permutations. -/

@[expose] public section

namespace Rubik.Network

/-- Encode a Boolean label for each wire in a bit vector. -/
def pack {n : ℕ} (bits : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn bits)).cast (List.length_ofFn)

@[simp] theorem getLsbD_pack {n : ℕ} (bits : Fin n → Bool) (i : Fin n) :
    (pack bits).getLsbD i.val = bits i := by
  rw [pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

/-- A transposition of wires acts on the color labels stored on them. -/
def colorSwap {n : ℕ} {C : Type*} (pair : Fin n × Fin n) : Equiv.Perm (Fin n → C) where
  toFun q := q ∘ Equiv.swap pair.1 pair.2
  invFun q := q ∘ Equiv.swap pair.1 pair.2
  left_inv q := by funext i; simp
  right_inv q := by funext i; simp

def colorNetwork {n : ℕ} {C : Type*} (stages : List (List (Fin n × Fin n))) :
    List (Equiv.Perm (Fin n → C)) :=
  stages.map (Rubik.eval colorSwap)

theorem pack_colorSwap {n : ℕ} {C : Type*} (flag : C → Bool)
    (pair : Fin n × Fin n) (q : Fin n → C) :
    pack (flag ∘ colorSwap pair q) = bitSwap pair (pack (flag ∘ q)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (pack (flag ∘ colorSwap pair q)).getLsbD (⟨i, hi⟩ : Fin n).val =
    (swapBits pair.1 pair.2 (pack (flag ∘ q))).getLsbD (⟨i, hi⟩ : Fin n).val
  rw [getLsbD_swapBits, getLsbD_pack, getLsbD_pack]
  rfl

private theorem packing_commutes {n : ℕ} {C : Type*} (flag : C → Bool)
    (swaps : List (Fin n × Fin n)) (q : Fin n → C) :
    pack (flag ∘ eval colorSwap swaps q) = eval bitSwap swaps (pack (flag ∘ q)) := by
  induction swaps generalizing q with
  | nil => rfl
  | cons s swaps ih =>
    simp only [eval_cons, Equiv.Perm.mul_apply, ih, pack_colorSwap]

private theorem packing_stages_commute {n : ℕ} {C : Type*} (flag : C → Bool)
    (swaps : List (List (Fin n × Fin n))) (q : Fin n → C) :
    pack (flag ∘ eval id (colorNetwork swaps) q) =
      eval id (bitNetwork swaps) (pack (flag ∘ q)) := by
  induction swaps generalizing q with
  | nil => rfl
  | cons s swaps ih =>
    simp only [colorNetwork, bitNetwork, List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq]
    change pack (flag ∘ eval id (colorNetwork swaps) (eval colorSwap s q)) =
      eval id (bitNetwork swaps) (eval bitSwap s (pack (flag ∘ q)))
    rw [ih, packing_commutes]

/-- A routing witness for a binary projection lifts to the very same sequence of
wire permutations on a coloring, regardless of the extra labels it carries. -/
theorem lift_binary_routing {n : ℕ} {C : Type*} (flag : C → Bool)
    (stages : List (List (Fin n × Fin n))) (q : Fin n → C) (target : BitVec n)
    (h : CanSolve (bitNetwork stages) target (pack (flag ∘ q))) :
    ∃ q' : Fin n → C, CanSolve (colorNetwork stages) q' q ∧
      ∀ i : Fin n, flag (q' i) = target.getLsbD i.val := by
  obtain ⟨steps, hsub, hgoal⟩ := h
  obtain ⟨selected, hsel, rfl⟩ := List.sublist_map_iff.mp hsub
  let q' := eval id (colorNetwork selected) q
  refine ⟨q', ⟨colorNetwork selected, hsel.map _, rfl⟩, fun i => ?_⟩
  have heq : pack (flag ∘ q') = target := (packing_stages_commute flag selected q).trans hgoal
  calc
    _ = (pack (flag ∘ q')).getLsbD i.val := (getLsbD_pack _ i).symm
    _ = _ := congrArg (fun b : BitVec n => b.getLsbD i.val) heq

private theorem cpop_ofBoolListLE (bits : List Bool) :
    (BitVec.ofBoolListLE bits).cpop.toNat = bits.count true := by
  induction bits with
  | nil => decide
  | cons bit bits ih =>
    simp only [BitVec.toNat_cpop] at ih
    simp only [BitVec.toNat_cpop, List.length_cons, BitVec.ofBoolListLE]
    rw [BitVec.cpopNatRec_concat_of_lt (by omega), Nat.add_sub_cancel, ih]
    cases bit <;> simp [Nat.add_comm]

theorem cpop_pack {n : ℕ} (bits : Fin n → Bool) :
    (pack bits).cpop.toNat = (Finset.univ.filter fun i => bits i = true).card := by
  rw [pack, BitVec.cpop_cast, BitVec.toNat_cast, cpop_ofBoolListLE]
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have hnodup := (List.nodup_finRange n).filter bits
  have heq :
      ((List.finRange n).filter bits).toFinset = (Finset.univ.filter fun i => bits i = true) := by
    ext i
    simp
  rw [← heq, List.toFinset_card_of_nodup hnodup]
  simp [Function.comp_def]


private theorem eval_pair {S : Type*} (stages : List (Equiv.Perm S)) (x y : S) :
    eval id (stages.map (fun p => p.prodCongr p)) (x, y) =
      (eval id stages x, eval id stages y) := by
  induction stages generalizing x y with
  | nil => rfl
  | cons p stages ih =>
    simp only [List.map_cons, eval_cons, Equiv.Perm.mul_apply, id_eq, Equiv.prodCongr_apply, ih]
    rfl

/-- A witness for a pair of projections uses a common subsequence for both. -/
theorem lift_ternary_routing {n : ℕ} {C : Type*} (first second : C → Bool)
    (stages : List (List (Fin n × Fin n))) (q : Fin n → C) (target : BitVec n × BitVec n)
    (h : CanSolve (pairNetwork stages) target (pack (first ∘ q), pack (second ∘ q))) :
    ∃ q' : Fin n → C, CanSolve (colorNetwork stages) q' q ∧
      (∀ i : Fin n, first (q' i) = target.1.getLsbD i.val) ∧
      (∀ i : Fin n, second (q' i) = target.2.getLsbD i.val) := by
  obtain ⟨steps, hsub, hgoal⟩ := h
  unfold pairNetwork at hsub
  obtain ⟨bits, hbits, rfl⟩ := List.sublist_map_iff.mp hsub
  obtain ⟨selected, hsel, rfl⟩ := List.sublist_map_iff.mp hbits
  rw [eval_pair] at hgoal
  let q' := eval id (colorNetwork selected) q
  refine ⟨q', ⟨colorNetwork selected, hsel.map _, rfl⟩, ?_, ?_⟩
  · intro i
    have he : pack (first ∘ q') = target.1 :=
      (packing_stages_commute first selected q).trans (congrArg Prod.fst hgoal)
    rw [← he, getLsbD_pack]
    rfl
  · intro i
    have he : pack (second ∘ q') = target.2 :=
      (packing_stages_commute second selected q).trans (congrArg Prod.snd hgoal)
    rw [← he, getLsbD_pack]
    rfl

end Rubik.Network
