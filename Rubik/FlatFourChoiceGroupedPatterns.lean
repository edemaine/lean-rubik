module

import all Rubik.FlatTernaryGroupedPatterns
public import Rubik.FlatTernaryGroupedPatterns
public import Rubik.FlatFourChoiceGroupedBudget
import Mathlib.Tactic

/-! A packed row mask identifies exactly one four-choice row pattern. Thus the
sorted runs partition the columns in the same groups as the move proof. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.GroupedRAM

open Rubik.Flat.Ternary.GroupedRAM (run_of_equal_key)

export Rubik.Flat.Ternary.GroupedRAM (representative first_key)

open Finset Cube.StripEmission

theorem virtual_mask_eq {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (j k : Fin m) :
    stripRecord (virtualBit enumerate hit) j / m = stripRecord (virtualBit enumerate hit) k / m ↔
      columnPattern hit rows j = columnPattern hit rows k := by
  rw [stripRecord_mask_eq]
  constructor
  · intro hh
    funext i
    let a := enumerate.symm i
    have h₀ := hh (finProdFinEquiv (a, 0))
    have h₁ := hh (finProdFinEquiv (a, 1))
    simp only [virtualBit, Equiv.symm_apply_apply, a, Equiv.apply_symm_apply, Fin.val_zero,
      Fin.val_one, one_ne_zero] at h₀ h₁
    have h : ∀ (p r : Fin 4), p.val.testBit 0 = r.val.testBit 0 →
        p.val.testBit 1 = r.val.testBit 1 → p = r := by decide
    exact h _ _ h₀ h₁
  · intro hp slot
    have h := congrFun hp (enumerate (finProdFinEquiv.symm slot).1)
    simp only [columnPattern] at h
    unfold virtualBit
    dsimp only
    rw [h]

theorem columns_eq {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 4) (hm : 0 < m) (keys : List ℕ)
    (hp : keys.Perm (stripRecords (virtualBit enumerate hit))) (hs : keys.Pairwise (· ≤ ·))
    {r : Run} (hr : r ∈ runs m keys) :
    r.columns m = colsOf hit (columnPattern hit rows (representative hm r)) := by
  let bits := virtualBit enumerate hit
  let record := stripRecord bits
  have hrKey := first_key bits hm keys hp hr
  have same (j : Fin m) : record j / m = r.first / m ↔
      columnPattern hit rows j = columnPattern hit rows (representative hm r) := by
    rw [← hrKey]
    exact virtual_mask_eq enumerate hit j _
  ext j
  rw [mem_columns, colsOf]
  simp only [mem_filter, mem_univ, true_and, ← same]
  constructor
  · rintro ⟨v, hv, hj⟩
    have hkey : v ∈ keys := by
      rw [← runs_flatten m keys]
      exact List.mem_flatMap.mpr ⟨r, hr, hv⟩
    obtain ⟨k, _, hk⟩ := List.mem_map.mp (hp.mem_iff.mp hkey)
    change record k = v at hk
    have he : k = j := by
      apply Fin.ext
      rw [← stripRecord_column bits k]
      change record k % m = j.val
      rw [hk, hj]
    rw [← he, hk]
    exact runs_homogeneous hr hv
  · intro hj
    have hkey : record j ∈ keys := hp.mem_iff.mpr (List.mem_map_of_mem (List.mem_finRange j))
    rw [← runs_flatten m keys] at hkey
    obtain ⟨s, hs', hv⟩ := List.mem_flatMap.mp hkey
    have hsame : r = s := run_of_equal_key keys hs hr hs' (hj.symm.trans (runs_homogeneous hs' hv))
    exact ⟨record j, hsame ▸ hv, stripRecord_column bits j⟩

end Rubik.Flat.FourChoice.GroupedRAM
