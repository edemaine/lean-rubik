module

public import Rubik.FlatTernaryGroupedRAM
public import Rubik.FlatTernaryGeometryTime
import Mathlib.Tactic

/-! The sorted word-RAM emitter preserves the strip move budget. Every two
bits describe the two sides of one actual row. -/

@[expose] public section

namespace Rubik.Flat.Ternary.GroupedRAM

open Finset
open Cube.StripEmission (runs)

def virtualBit {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (slot : Fin (h * 2)) (j : Fin m) : Bool :=
  let p := finProdFinEquiv.symm slot
  decide (hit (enumerate p.1).val j = if p.2.val = 0 then 1 else 2)

private def patternBit {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (pat : Pattern rows) (slot : Fin (h * 2)) : Bool :=
  let p := finProdFinEquiv.symm slot
  decide (pat (enumerate p.1) = if p.2.val = 0 then 1 else 2)

theorem virtual_runs_le {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·)) :
    (runs m keys).length ≤ ((univ : Finset (Fin m)).image (columnPattern hit rows)).card := by
  rw [runs_length_eq_image (virtualBit enumerate hit) keys hp hs]
  let encode (p : Pattern rows) := (Network.pack (patternBit enumerate p)).toNat
  have hk (j : Fin m) : stripRecord (virtualBit enumerate hit) j / m =
      encode (columnPattern hit rows j) := by
    rw [stripRecord_mask]
    rfl
  simp_rw [hk]
  change ((univ : Finset (Fin m)).image (encode ∘ columnPattern hit rows)).card ≤ _
  rw [← image_image]
  exact card_image_le

theorem wide_output_length_le {m h u : ℕ} (q : Board (Fin m) (Fin m)) (t : ℕ)
    (hq : ∀ i j, valid (q i j) = true) (hu : 0 < u) (hu64 : 64 ≤ u)
    (enumerate : Fin h ≃ RectangleStage.stripRows m (wide u) t)
    (l : Layout) (keys : List ℕ)
    (hrows : l.rows = h * 2) (hcols : l.cols = m)
    (hp : keys.Perm (stripRecords (virtualBit enumerate (Deterministic.first (Deterministic.prepared q u) hu))))
    (hs : keys.Pairwise (· ≤ ·)) :
    ((Cube.StripTurnsRAM.outputWords (emitLayout l 0) (template false) (runs l.cols keys)).length : ℝ)
      ≤ m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u) := by
  have hrun := (virtual_runs_le enumerate _ keys hp hs).trans
    (Deterministic.first_patterns_le q t hq hu hu64)
  have hrows' : h ≤ wide u := by
    have hh := Fintype.card_congr enumerate
    rw [Fintype.card_fin, Fintype.card_coe] at hh
    rw [hh]
    exact RectangleStage.stripRows_card_le _ _ _ (by unfold wide; omega)
  have hk : keys.length = m := hp.length_eq.trans (by simp [stripRecords])
  have hl := output_length_le l false keys
  rw [hrows, hcols, hk] at hl
  calc
    _ ≤ (m : ℝ) + 2 * (h * 2 : ℕ) * (runs m keys).length := by
      rw [hcols]
      exact_mod_cast hl
    _ ≤ m + 4 * wide u * ((2 : ℝ) ^ dense u + 3 * m * decay ^ u) := by
      have hr' : (2 : ℝ) * (h * 2 : ℕ) ≤ 4 * wide u := by
        have h' : (h : ℝ) ≤ wide u := by exact_mod_cast hrows'
        push_cast
        linarith
      gcongr
      exact (by exact_mod_cast hrun :
        ((runs m keys).length : ℝ) ≤ (2 : ℝ) ^ dense u + (Deterministic.exceptionalCols q u t).card).trans
        (add_le_add_right (Deterministic.exceptionalCols_le q t hq hu) _)


private theorem time_le (l : Layout) {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (hc : l.cols = m)
    (hh : l.rows ≤ 2 * w) (hk : l.keyBits ≤ 4 * w) : time l ≤ 370 * (m * w) := by
  unfold time StripRecordsRAM.prepareTime Cslib.Algorithms.WordRAM.RadixSort.timeBound
  rw [hc]
  calc
    _ ≤ (10 * (2 * w) + 12) * m + 2 + (4 * w * (22 * m + 15) + 5) +
        (100 + 39 * (2 * w)) * m + 3 := by gcongr
    _ = 186 * (m * w) + 112 * m + 60 * w + 10 := by ring
    _ ≤ _ := by
      have hm' : m ≤ m * w := Nat.le_mul_of_pos_right _ hw
      have hw' : w ≤ m * w := Nat.le_mul_of_pos_left _ hm
      have hp : 1 ≤ m * w := by omega
      omega

/-- Charge the native grouping and emission code for all strips, allowing
a short final strip and the empty strips in the parity schedule. -/
theorem stage_time_le {m w : ℕ} (hm : 0 < m) (hw : 0 < w) (hw' : w ≤ m)
    (layout : ℕ → Layout) (hc : ∀ t, (layout t).cols = m)
    (hh : ∀ t, (layout t).rows ≤ 2 * w) (hk : ∀ t, (layout t).keyBits ≤ 4 * w) :
    (∑ t ∈ range (Sparse.oddStripCount m w), time (layout t)) ≤ 1110 * m ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ range (Sparse.oddStripCount m w), 370 * (m * w) :=
      sum_le_sum (fun t _ => time_le (layout t) hm hw (hc t) (hh t) (hk t))
    _ = 370 * (m * (Sparse.oddStripCount m w * w)) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      ac_rfl
    _ ≤ 370 * (m * (3 * m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (strip_count_mul_width_le hw'))
    _ = _ := by ring

end Rubik.Flat.Ternary.GroupedRAM
