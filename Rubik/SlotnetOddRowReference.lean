module

public import Rubik.SlotnetRowRandomization
public import Rubik.OddExceptionalPackets
public import Rubik.OddWholeCube
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic

/-! The row randomizer extends to odd cubes by correcting the axial centers
with middle-slice turns, which disappear upon deleting the middle slices. -/

@[expose] public section

namespace Rubik.Cube.SlotnetRowRandomization

open Equiv

/-- Delete middle turns and embed the remaining depths in a padded even cube. -/
def ordinaryTurn {m : ℕ} (t : Odd.Move m) : List (Move (m + 1)) :=
  (Odd.projectMove t).map (mapMove Fin.castSucc)

def ordinaryWord {m : ℕ} (w : List (Odd.Move m)) : List (Move (m + 1)) :=
  w.flatMap ordinaryTurn

@[simp] theorem ordinaryWord_append {m : ℕ} (u v : List (Odd.Move m)) :
    ordinaryWord (u ++ v) = ordinaryWord u ++ ordinaryWord v :=
  List.flatMap_append

private theorem ordinaryTurn_inverse {m : ℕ} (t : Odd.Move m) :
    ordinaryTurn (Odd.inverse t) = (ordinaryTurn t).map inverse := by
  rcases t with ⟨a, _ | ⟨d, s⟩, t⟩ <;> cases t <;> rfl

theorem ordinaryWord_undo {m : ℕ} (w : List (Odd.Move m)) :
    ordinaryWord (undo Odd.inverse w) = undo inverse (ordinaryWord w) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have hrev : (ordinaryTurn t).reverse = ordinaryTurn t := by
      rcases t with ⟨a, _ | c, θ⟩ <;> rfl
    simp only [undo, List.reverse_cons, List.map_append, List.map_singleton,
      ordinaryWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, ordinaryTurn_inverse, hrev] at ih ⊢
    rw [ih]

private theorem ordinaryWord_collapse (w : List (Move 2)) (h : ∀ t ∈ w, t.2.1.1 ≠ 2) :
    ordinaryWord (w.map (Odd.collapseMove (m := 1))) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [List.map_cons, ordinaryWord, List.flatMap_cons]
    change ordinaryTurn (Odd.collapseMove t) ++ ordinaryWord (w.map Odd.collapseMove) = _
    rw [ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    have ht := h t List.mem_cons_self
    rcases t with ⟨a, ⟨d, b⟩, turn⟩
    fin_cases d <;> first | rfl | exact (ht rfl).elim

private def axialCorrection : List (Odd.Move 1) :=
  ((parseReferenceWord "2F 3R 2U' 3R' 2U L' 2U' 3R 2U 3R' L 2F'").getD []).map Odd.collapseMove

private def oddSeed : List (Odd.Move 1) :=
  cycleSeed.map Odd.collapseMove ++ axialCorrection

@[instance_reducible] private def oddReferenceStickers : Fintype (Odd.Sticker 1) :=
  Fintype.subtype ((Finset.univ : Finset (Odd.Slot 1)).filter Odd.OnSurface) (by simp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem oddSeed_local (tag : Option (Fin 2)) :
    eval (Odd.localAction tag) oddSeed = 1 := by
  let entries : Finset (Option (Fin 2) × Odd.Sticker 1) :=
    (Finset.univ : Finset (Option (Fin 2))).product oddReferenceStickers.elems
  let test (p : Option (Fin 2) × Odd.Sticker 1) : Prop :=
    ((eval (Odd.localAction p.1) oddSeed) p.2).val ≠ p.2.val
  let testDec (p : Option (Fin 2) × Odd.Sticker 1) : Decidable (test p) :=
    inferInstanceAs (Decidable ((_ : Odd.Slot 1) ≠ _))
  let failing := @Finset.filter _ test testDec entries
  have hc : failing.card = 0 := by decide +kernel
  apply Equiv.ext
  intro s
  apply Subtype.ext
  by_contra hn
  have hm : (tag, s) ∈ failing := by
    refine (@Finset.mem_filter _ test testDec _ _).mpr ⟨?_, hn⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, oddReferenceStickers.complete s⟩
  rw [Finset.card_eq_zero.mp hc] at hm
  exact Finset.notMem_empty _ hm

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem axialCorrection_ordinary :
    Realizes exceptional (1 : Perm (Fin 24)) (ordinaryWord axialCorrection) := by
  let w := ordinaryWord axialCorrection
  have hrow : ∀ s : Sticker 2, (rowAction w s).val = s.val := by decide +kernel
  have houter : ∀ s : Sticker 2, (outerAction w s).val = s.val := by decide +kernel
  exact ⟨by decide +kernel, fun i => Subtype.ext (hrow _),
    Equiv.ext fun s => Subtype.ext (houter s), fun s _ => Subtype.ext (hrow s)⟩

private theorem oddSeed_ordinary : Realizes exceptional seedPerm (ordinaryWord oddSeed) := by
  rw [oddSeed, ordinaryWord_append, ordinaryWord_collapse cycleSeed seedRealizes.1]
  simpa only [one_mul] using seedRealizes.append axialCorrection_ordinary

private def pairedGroup : Subgroup (Perm (Fin 24)) where
  carrier := {p | ∃ w : List (Odd.Move 1), Realizes exceptional p (ordinaryWord w) ∧
    ∀ tag : Option (Fin 2), eval (Odd.localAction tag) w = 1}
  one_mem' := ⟨[], by simp [Realizes, rowAction, outerAction, batchWord, ordinaryWord], fun _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨u, hu, hU⟩ ⟨v, hv, hV⟩
    exact ⟨v ++ u, by rw [ordinaryWord_append]; exact hv.append hu,
      fun tag => by rw [eval_append, hU tag, hV tag, mul_one]⟩
  inv_mem' := by
    rintro p ⟨u, hu, hU⟩
    exact ⟨undo Odd.inverse u, by rw [ordinaryWord_undo]; exact hu.undo,
      fun tag => by rw [eval_undo _ _ (Odd.localAction_inverse tag), hU tag, inv_one]⟩

/-- An odd-cube row word whose ordinary part realizes the chosen even wire
permutation and whose every exceptional projection is the identity. -/
theorem exists_paired_row_word (p : Perm (Fin 24)) (hp : p ∈ alternatingGroup (Fin 24)) :
    ∃ w : List (Odd.Move 1), Realizes exceptional p (ordinaryWord w) ∧
      ∀ tag : Option (Fin 2), eval (Odd.localAction tag) w = 1 := by
  change p ∈ pairedGroup
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating] at hp
  apply (show Subgroup.closure {σ : Perm (Fin 24) | σ.IsThreeCycle} ≤ pairedGroup from ?_) hp
  rw [Subgroup.closure_le]
  intro q hq
  have seedThree : seedPerm.IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
  have hconj : IsConj seedPerm q :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (seedThree.cycleType.trans hq.cycleType.symm)
  obtain ⟨r, hr⟩ := isConj_iff.mp hconj
  obtain ⟨w, hw⟩ := exists_row_word r
  let odd := w.map (Odd.collapseMove (m := 1))
  have he : ordinaryWord odd = w := ordinaryWord_collapse w hw.1
  refine ⟨undo Odd.inverse odd ++ oddSeed ++ odd, ?_, fun tag => ?_⟩
  · rw [ordinaryWord_append, ordinaryWord_append, ordinaryWord_undo, he]
    exact hr ▸ conjugate_realizes hw oddSeed_ordinary
  · rw [eval_append, eval_append, eval_undo _ _ (Odd.localAction_inverse tag),
      oddSeed_local, one_mul, mul_inv_cancel]

end Rubik.Cube.SlotnetRowRandomization
