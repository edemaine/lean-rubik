module

public import Rubik.FlatTernaryGroupedBudget
public import Rubik.FlatTernaryGroupedRAM
public import Rubik.FlatFourChoiceGeometryTime
import Mathlib.Tactic

/-! The sorted word-RAM emitter preserves the strip move budget. Every two
bits describe the two sides of one actual row. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.GroupedRAM

export Rubik.Flat.Ternary.GroupedRAM (stage_time_le)

export Rubik.Flat.Ternary.GroupedRAM (Layout time sortBank emitBank emitLayout template code runs_length_eq_image output_length_le)

open Finset
open Cube.StripEmission (runs)

def virtualBit {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (slot : Fin (h * 2)) (j : Fin m) : Bool :=
  let p := finProdFinEquiv.symm slot
  (hit (enumerate p.1).val j).val.testBit p.2.val

private def patternBit {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (pat : Pattern rows) (slot : Fin (h * 2)) : Bool :=
  let p := finProdFinEquiv.symm slot
  (pat (enumerate p.1)).val.testBit p.2.val

theorem virtual_runs_le {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (keys : List ℕ)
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


end Rubik.Flat.FourChoice.GroupedRAM
