module

public import Rubik.FlatTernaryGroupedBudget
import Mathlib.Tactic

/-! A packed row mask identifies exactly one ternary row pattern. Thus the
sorted runs partition the columns in the same groups as the move proof. -/

@[expose] public section

namespace Rubik.Flat.Ternary.GroupedRAM

open Finset Cube.StripEmission

theorem virtual_mask_eq {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (j k : Fin m) :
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
      Fin.val_one, ite_eq_left, one_ne_zero] at h₀ h₁
    have h : ∀ (p r : Fin 3), decide (p = 1) = decide (r = 1) →
        decide (p = 2) = decide (r = 2) → p = r := by decide
    exact h _ _ h₀ h₁
  · intro hp slot
    have h := congrFun hp (enumerate (finProdFinEquiv.symm slot).1)
    simp only [columnPattern] at h
    unfold virtualBit
    dsimp only
    rw [h]

def representative {m : ℕ} (hm : 0 < m) (r : Run) : Fin m :=
  ⟨r.first % m, Nat.mod_lt _ hm⟩

theorem first_key {m w : ℕ} (hit : Fin w → Fin m → Bool) (hm : 0 < m)
    (keys : List ℕ) (hp : keys.Perm (stripRecords hit)) {r : Run} (hr : r ∈ runs m keys) :
    stripRecord hit (representative hm r) = r.first := by
  have h : r.first ∈ keys := by
    rw [← runs_flatten m keys]
    exact List.mem_flatMap.mpr ⟨r, hr, by simp [Run.records]⟩
  obtain ⟨j, _, hj⟩ := List.mem_map.mp (hp.mem_iff.mp h)
  have he : representative hm r = j := by
    apply Fin.ext
    change r.first % m = j.val
    rw [← hj, stripRecord_column]
  rwa [he]

private theorem run_of_equal_key {m : ℕ} (keys : List ℕ) (hs : keys.Pairwise (· ≤ ·))
    {r s : Run} (hr : r ∈ runs m keys) (ht : s ∈ runs m keys)
    (he : r.first / m = s.first / m) : r = s := by
  let rs := runs m keys
  let f (r : Run) := r.first / m
  have hn : (rs.map f).Nodup :=
    (List.pairwise_map.mpr (runs_masks_increasing m keys hs)).imp fun h => ne_of_lt h
  obtain ⟨i, hi, hr'⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, hs'⟩ := List.mem_iff_getElem.mp ht
  have hi' : i < (rs.map f).length := by simp [rs, hi]
  have hj' : j < (rs.map f).length := by simp [rs, hj]
  have hh : (rs.map f)[i]'hi' = (rs.map f)[j]'hj' := by
    simpa only [List.getElem_map, rs, f, hr', hs'] using he
  have hij : i = j := hn.getElem_inj.mp hh
  subst j
  exact hr'.symm.trans hs'

theorem columns_eq {m h : ℕ} {rows : Finset (Fin m)} (enumerate : Fin h ≃ rows)
    (hit : Fin m → Fin m → Fin 3) (hm : 0 < m) (keys : List ℕ)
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

end Rubik.Flat.Ternary.GroupedRAM
