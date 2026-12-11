module

public import Rubik.FlatFourChoiceGatherRouteRAM
public import Rubik.FlatFourChoiceGeometryTime
import all Rubik.FlatFourChoiceDeterministic
import Mathlib.Tactic

/-! Identify the words produced by the block router with the four-choice
symbol and two tail bits of the deterministic flat-cube solver. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.GatherRouteRAM

open Cslib.WordRAM BlockTable Deterministic
open Conjugated (parity)
open RouteLabelsRAM (taggedOrbit allowedWord routeTable routeLabel)

attribute [local irreducible] blockSize

def startRow (u t : ℕ) (b : Fin (blocks u)) : ℕ := t * wide u + b.val * blockSize

def height (m u t : ℕ) (b : Fin (blocks u)) : ℕ :=
  min blockSize (min (m - startRow u t b) (wide u - b.val * blockSize))

theorem height_le (m u t : ℕ) (b : Fin (blocks u)) : height m u t b ≤ blockSize := min_le_left ..

theorem contains_iff {m u t : ℕ} (b : Fin (blocks u)) (z : Fin blockSize) :
    z.val < height m u t b ↔ startRow u t b + z.val < m ∧ b.val * blockSize + z.val < wide u := by
  rw [height, lt_min_iff, lt_min_iff]
  have hz := z.isLt
  omega

def actualRow {m u t : ℕ} (b : Fin (blocks u)) (z : Fin blockSize)
    (hz : z.val < height m u t b) : Fin m :=
  ⟨startRow u t b + z.val, ((contains_iff b z).mp hz).1⟩

private theorem rowAt_block {m u t : ℕ} (b : Fin (blocks u)) (z : Fin blockSize) :
    rowAt m u t (finProdFinEquiv (b, z)).val =
      if hz : z.val < height m u t b then some (actualRow b z hz) else none := by
  unfold rowAt
  have hmul : blockSize * b.val = b.val * blockSize := Nat.mul_comm ..
  change (if h : t * wide u + (z.val + blockSize * b.val) < m ∧
        z.val + blockSize * b.val < wide u then some (⟨t * wide u + (z.val + blockSize * b.val), h.1⟩ : Fin m) else none) = _
  by_cases hz : z.val < height m u t b
  · obtain ⟨hm, hw⟩ := (contains_iff b z).mp hz
    unfold startRow at hm
    rw [dite_eq_left hz, dite_eq_left ⟨by omega, by omega⟩]
    exact congrArg some (Fin.ext (by simp only [actualRow, startRow]; omega))
  · rw [dite_eq_right hz, dite_eq_right (fun h => hz ((contains_iff b z).mpr ⟨by
      unfold startRow
      omega, by omega⟩))]

private theorem actualRow_block {m u t : ℕ} (hu : 0 < u) (b : Fin (blocks u))
    (z : Fin blockSize) (hz : z.val < height m u t b) :
    (actualRow b z hz).val / wide u = t ∧ rowIndex hu (actualRow b z hz) = (b, z) := by
  have hw : 0 < wide u := by unfold wide; omega
  have he : (actualRow b z hz).val = t * wide u + (b.val * blockSize + z.val) := by
    simp only [actualRow, startRow]
    omega
  have hmod := ((contains_iff b z).mp hz).2
  constructor
  · rw [he, Nat.mul_comm t (wide u), Nat.mul_add_div hw, Nat.div_eq_of_lt hmod, Nat.add_zero]
  · apply finProdFinEquiv.injective
    apply Fin.ext
    simp only [rowIndex, Equiv.apply_symm_apply]
    change (actualRow b z hz).val % wide u = z.val + blockSize * b.val
    rw [he, Nat.mul_comm t (wide u), Nat.mul_add_mod, Nat.mod_eq_of_lt hmod]
    rw [Nat.mul_comm blockSize b.val, Nat.add_comm]

/-- The router reads a column followed by its fixed dummy padding. The
three decoded symbols agree with the deterministic move proof. -/
theorem exec_correct {W m u t : ℕ} (l : Layout) (q : Board (Fin m) (Fin m))
    (hu : 0 < u) (j : Fin m) (b : Fin (blocks u)) (x : Data 51)
    (hr : Registers l x) (h : Valid l W x.mem) (hh : l.router.realRows = height m u t b)
    (hread : ∀ (z : Fin blockSize) (hz : z.val < height m u t b),
      x.mem (StridedLookupRAM.sourceAt (gather l) z.val) =
        taggedOrbit (parity ((actualRow b z hz).val / wide u))
          (parity ((actualRow b z hz).val / dense u)) (q (actualRow b z hz) j)) :
    ∃ y, ExecWithin W code x y (47 * blockSize + 14) ∧
      (∀ (z : Fin blockSize) (hz : z.val < height m u t b),
        let i := actualRow b z hz
        let k := y.mem (l.router.output + z.val)
        k < 16 ∧ k % 4 = (first q hu i j).val ∧ k.testBit 2 = tail q hu 0 i j ∧
          k.testBit 3 = tail q hu 1 i j) ∧
      ∀ p, ¬(l.router.source ≤ p ∧ p < l.router.source + blockSize) →
        ¬(l.router.digits ≤ p ∧ p < l.router.digits + blockSize) →
        ¬(l.router.output ≤ p ∧ p < l.router.output + l.router.realRows) → y.mem p = x.mem p := by
  let r := blockRequest q u t j b
  have hreq (z : Fin blockSize) : allowedWord (blockWord l x.mem z) = BlockLookupRAM.bitmap (r z) := by
    unfold r blockRequest blockWord
    rw [rowAt_block, hh]
    by_cases hz : z.val < height m u t b
    · rw [dite_eq_left hz, ite_eq_left hz, hread z hz, RouteLabelsRAM.allowedWord_tagged]
    · rw [dite_eq_right hz, ite_eq_right hz]
      change allowedWord 64 = BlockLookupRAM.bitmap (Finset.univ : Finset (Fin 16))
      decide
  obtain ⟨y, hy, hlabel, hf⟩ := exec l r x hr h hreq
  refine ⟨y, hy, ?_, hf⟩
  intro z hz
  let i := actualRow b z hz
  have hrr := actualRow_block hu b z hz
  have hsel : selectFirst q hu i j = lookup r z := by
    simp [selectFirst, masks, i, r, hrr.1, hrr.2]
  have hout := hlabel z (hh.symm ▸ hz)
  rw [blockWord, hh, ite_eq_left hz, hread z hz, ← hsel, RouteLabelsRAM.routeTable_tagged] at hout
  simp only [hout, first, tail]
  refine ⟨?_, RouteLabelsRAM.label_bits _ _ _ _⟩
  unfold routeLabel
  have ha := (symbol (parity (i.val / wide u)) (parity (i.val / dense u)) (selectFirst q hu i j)).isLt
  have hb := ((tailFor (parity (i.val / wide u)) (parity (i.val / dense u))
    (symbol (parity (i.val / wide u)) (parity (i.val / dense u)) (selectFirst q hu i j))
      (q i j)).getD 0).isLt
  dsimp only
  change _ + 4 * _ < 16
  omega

/-- Every physical row is visited by exactly one real slot in the
padded strip schedule. -/
theorem row_covered {m u : ℕ} (hu : 0 < u) (i : Fin m) :
    ∃ (t : Fin (Sparse.oddStripCount m (wide u))) (b : Fin (blocks u))
      (z : Fin blockSize) (hz : z.val < height m u t.val b), actualRow b z hz = i := by
  let t : Fin (Sparse.oddStripCount m (wide u)) := ⟨i.val / wide u,
    (Nat.div_le_div_right i.isLt.le).trans_lt (Sparse.oddStripCount_bounds ..).1⟩
  let p := rowIndex hu i
  have hi : i ∈ RectangleStage.stripRows m (wide u) t.val := by
    simp [RectangleStage.stripRows, t]
  have hh := rowAt_rowIndex hu i hi
  have hblock := rowAt_block (t := t.val) p.1 p.2 (m := m)
  rw [show finProdFinEquiv (p.1, p.2) = finProdFinEquiv (rowIndex hu i) from rfl, hh] at hblock
  split at hblock
  · rename_i h
    exact ⟨t, p.1, p.2, h, (Option.some.inj hblock).symm⟩
  · contradiction

theorem actualRow_injective {m u t s : ℕ} (hu : 0 < u) (b c : Fin (blocks u))
    (z v : Fin blockSize) (hz : z.val < height m u t b) (hv : v.val < height m u s c)
    (he : actualRow b z hz = actualRow c v hv) :
    t = s ∧ b = c ∧ z = v := by
  have h₁ := actualRow_block hu b z hz
  have h₂ := actualRow_block hu c v hv
  rw [he] at h₁
  exact ⟨h₁.1.symm.trans h₂.1, (Prod.mk.inj (h₁.2.symm.trans h₂.2)).1,
    (Prod.mk.inj (h₁.2.symm.trans h₂.2)).2⟩

end Rubik.Flat.FourChoice.GatherRouteRAM
