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
  simpa only [← Nat.mul_assoc, Nat.reduceMul] using substripWidth_bounds i u

def stripSortTime (m u : ℕ) (i : Fin 61) (rows : ℕ) : ℕ :=
  (rows / substripWidth i u + 1) *
    RadixSort.timeBound m (substripWidth i u + Nat.log2 (m + 1) + 1)

def gridSortTimeFor {m : ℕ} (width : Fin 61 → ℕ) (W : ℕ) (D : Finset (Fin m)) : ℕ :=
  ∑ i : Fin 61, ((partitionStrips D W).map fun pair =>
    (pair.1.length / width i + 1) *
      RadixSort.timeBound m (width i + Nat.log2 (m + 1) + 1)).sum

def gridSortTime {m : ℕ} (u W : ℕ) (D : Finset (Fin m)) : ℕ :=
  ∑ i : Fin 61, ((partitionStrips D W).map fun pair =>
    stripSortTime m u i pair.1.length).sum

private theorem blockCount_mul_le {m w W : ℕ} (D : Finset (Fin m))
    (width : ℕ) (hw : w ≤ width) (hW : w ≤ W) (hm : w ≤ m + 1) :
    (((partitionStrips D W).map fun pair => pair.1.length / width + 1).sum) *
      w ≤ 3 * (m + 1) := by
  let P := partitionStrips D W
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
        ((Nat.mul_le_mul_left _ hw).trans (Nat.div_mul_le_self _ _)) _
    _ ≤ _ := by
      rw [hsplit]
      omega

/-- The radix calls over all stages cost quadratic time if the dense block
width controls the logarithm of the side length. -/
theorem gridSortTimeFor_le {m w W stretch rounding : ℕ} (D : Finset (Fin m)) (width : Fin 61 → ℕ)
    (hw : 0 < w) (hW : w ≤ W) (hm : w ≤ m + 1)
    (hwidth : ∀ i, w ≤ width i ∧ width i ≤ stretch * w)
    (hlog : Nat.log2 (m + 1) + 1 ≤ rounding * w) :
    gridSortTimeFor width W D ≤ 183 * ((stretch + rounding) * 37 + 5) * (m + 1) ^ 2 := by
  let P := partitionStrips D W
  let K := (stretch + rounding) * 37 + 5
  have hstage (i : Fin 61) :
      (P.map fun p => (p.1.length / width i + 1) * RadixSort.timeBound m (width i + (m + 1).log2 + 1)).sum ≤
        3 * K * (m + 1) ^ 2 := by
    have hcall (p : List (Fin (m + 1)) × List (Fin (m + 1))) (_hp : p ∈ P) :
        RadixSort.timeBound m (width i + Nat.log2 (m + 1) + 1) ≤ K * w * (m + 1) := by
      have hbit : width i + Nat.log2 (m + 1) + 1 ≤ (stretch + rounding) * w := by
        rw [Nat.add_mul]
        exact (Nat.add_assoc _ _ _).symm ▸ Nat.add_le_add (hwidth i).2 hlog
      have hlin : 22 * m + 15 ≤ 37 * (m + 1) := by omega
      have hconst : 5 ≤ 5 * (w * (m + 1)) := by
        exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hw (Nat.succ_pos _))
      unfold RadixSort.timeBound
      calc
        _ ≤ ((stretch + rounding) * w) * (37 * (m + 1)) + 5 * (w * (m + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul hbit hlin) hconst
        _ = _ := by dsimp [K]; ring
    calc
      _ ≤ (P.map fun p => (p.1.length / width i + 1) * (K * w * (m + 1))).sum := by
        apply List.sum_le_sum
        intro p hp
        exact Nat.mul_le_mul_left _ (hcall p hp)
      _ = (((P.map fun p => p.1.length / width i + 1).sum) * w) * (K * (m + 1)) := by
        rw [List.sum_map_mul_right]
        ring
      _ ≤ 3 * (m + 1) * (K * (m + 1)) :=
        Nat.mul_le_mul_right _ (blockCount_mul_le D (width i) (hwidth i).1 hW hm)
      _ = _ := by ring
  exact (Finset.sum_le_sum (fun i _ => hstage i)).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    dsimp [K]
    ring)

theorem gridSortTime_le {m u W rounding : ℕ} (D : Finset (Fin m))
    (hu : 0 < u) (hW : 176 * u ≤ W) (hm : 176 * u ≤ m + 1)
    (hlog : Nat.log2 (m + 1) + 1 ≤ rounding * (176 * u)) :
    gridSortTime u W D ≤ 183 * ((64 + rounding) * 37 + 5) * (m + 1) ^ 2 :=
  gridSortTimeFor_le D _ (Nat.mul_pos (by decide) hu) hW hm (fun i => width_bounds i u) hlog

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
