module

public import Rubik.Slotnet61Budget
public import Rubik.Slotnet61Asymptotics
public import CslibFrontier.Algorithms.WordRAM.RadixSort.Program
import Mathlib.Tactic

/-! Bound the total number of binary radix passes over the variable-width
sub-strips, including the padding block in every strip. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61

open Slotnet59 Cslib.Algorithms.WordRAM

private theorem width_bounds (i : Fin 61) (u : ℕ) :
    176 * u ≤ substripWidth i u ∧ substripWidth i u ≤ 64 * (176 * u) := by
  unfold substripWidth
  split_ifs <;> omega

def stripSortTime (m u : ℕ) (i : Fin 61) (rows cols : ℕ) : ℕ :=
  (rows / substripWidth i u + 1) *
    RadixSort.timeBound cols (substripWidth i u + Nat.log2 (m + 1) + 1)

def gridSortTime {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : ℕ :=
  ∑ i : Fin 61, ((partitionStrips D W).map fun pair =>
    stripSortTime m u i pair.1.length pair.2.length).sum

private theorem column_count {m W : ℕ} (D : Finset (Fin m))
    (pair : List (Fin (m + 1)) × List (Fin (m + 1))) (hp : pair ∈ partitionStrips D W) :
    pair.2.length ≤ m + 1 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  simp only [depthList, List.length_map, Finset.length_sort]
  exact (Finset.card_le_univ _).trans (by simp)

private theorem blockCount_mul_le {m u W : ℕ} (D : Finset (Fin m))
    (i : Fin 61) (hW : 176 * u ≤ W) (hm : 176 * u ≤ m + 1) :
    (((partitionStrips D W).map fun pair => pair.1.length / substripWidth i u + 1).sum) *
      (176 * u) ≤ 3 * (m + 1) := by
  let P := partitionStrips D W
  let w := 176 * u
  have hrows : (P.map fun pair => pair.1.length).sum ≤ m :=
    (partition_row_count D).trans_le ((Finset.card_le_univ D).trans_eq (Fintype.card_fin m))
  have hp : P.length * w ≤ (m + 1) + w := calc
    _ ≤ ((m + 1) / W + 1) * w := Nat.mul_le_mul_right _ (partitionStrips_count D W)
    _ ≤ (m + 1) + w := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right
        ((Nat.mul_le_mul_left _ hW).trans (Nat.div_mul_le_self _ _)) _
  have hsplit (xs : List (List (Fin (m + 1)) × List (Fin (m + 1)))) :
      (xs.map fun pair => pair.1.length + w).sum = (xs.map fun pair => pair.1.length).sum + xs.length * w := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, ih]
      omega
  rw [← List.sum_map_mul_right]
  calc
    _ ≤ (P.map fun pair => pair.1.length + w).sum := by
      apply List.sum_le_sum
      intro pair _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right
        ((Nat.mul_le_mul_left _ (width_bounds i u).1).trans (Nat.div_mul_le_self _ _)) _
    _ ≤ _ := by
      rw [hsplit]
      change w ≤ m + 1 at hm
      omega

/-- The radix calls over all stages cost quadratic time if the dense block
width controls the logarithm of the side length. -/
theorem gridSortTime_le {m u W rounding : ℕ} (D : Finset (Fin m))
    (hu : 0 < u) (hW : 176 * u ≤ W) (hm : 176 * u ≤ m + 1)
    (hlog : Nat.log2 (m + 1) + 1 ≤ rounding * (176 * u)) :
    gridSortTime u W D ≤ 183 * ((64 + rounding) * 37 + 5) * (m + 1) ^ 2 := by
  let P := partitionStrips D W
  let w := 176 * u
  let K := (64 + rounding) * 37 + 5
  have hw : 1 ≤ w := by dsimp [w]; omega
  have hstage (i : Fin 61) :
      (P.map fun p => stripSortTime m u i p.1.length p.2.length).sum ≤
        3 * K * (m + 1) ^ 2 := by
    have hcall (p : List (Fin (m + 1)) × List (Fin (m + 1))) (hp : p ∈ P) :
        RadixSort.timeBound p.2.length (substripWidth i u + Nat.log2 (m + 1) + 1) ≤ K * w * (m + 1) := by
      have hbit : substripWidth i u + Nat.log2 (m + 1) + 1 ≤ (64 + rounding) * w := by
        rw [Nat.add_mul]
        exact (Nat.add_assoc _ _ _).symm ▸ Nat.add_le_add (width_bounds i u).2 hlog
      have hcols := column_count D p hp
      have hlin : 22 * p.2.length + 15 ≤ 37 * (m + 1) := by omega
      have hconst : 5 ≤ 5 * (w * (m + 1)) := by
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hw (Nat.succ_pos _))
      unfold RadixSort.timeBound
      calc
        _ ≤ ((64 + rounding) * w) * (37 * (m + 1)) + 5 * (w * (m + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul hbit hlin) hconst
        _ = _ := by dsimp [K]; ring
    calc
      _ ≤ (P.map fun p => (p.1.length / substripWidth i u + 1) * (K * w * (m + 1))).sum := by
        apply List.sum_le_sum
        intro p hp
        exact Nat.mul_le_mul_left _ (hcall p hp)
      _ = (((P.map fun p => p.1.length / substripWidth i u + 1).sum) * w) * (K * (m + 1)) := by
        rw [List.sum_map_mul_right]
        ring
      _ ≤ 3 * (m + 1) * (K * (m + 1)) :=
        Nat.mul_le_mul_right _ (blockCount_mul_le D i hW hm)
      _ = _ := by ring
  exact (Finset.sum_le_sum (fun i _ => hstage i)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    dsimp [K]
    ring)

open Filter in
theorem gridSortTime_eventually :
    ∀ᶠ m : ℕ in atTop, ∀ D : Finset (Fin m),
      let u := integerWidthUnit (m + 1)
      gridSortTime u ((176 * u) ^ 2) D ≤ 447801 * (m + 1) ^ 2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp integerWidthUnit_admissible
  filter_upwards [eventually_ge_atTop N] with m hm
  intro D u
  have ⟨hu, hwidth, hlog⟩ := hN (m + 1) (by omega)
  have hW : 176 * u ≤ (176 * u) ^ 2 := by
    have h : 0 < 176 * u := Nat.mul_pos (by decide) hu
    nlinarith
  have h := gridSortTime_le D hu hW hwidth hlog
  norm_num at h
  exact h

end Rubik.Cube.Slotnet61
