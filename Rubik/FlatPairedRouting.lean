module

public import Rubik.FlatSparseRouting
public import Rubik.BinaryMaskCover
import Mathlib.Tactic

/-! Use the freedom to conjugate in both of the first two passes on
an orbit that needs neither. Each pass uses a covering family on one
half of each strip and allows arbitrary settings on the other half. -/

@[expose] public section

namespace Rubik.Flat.Paired

open Finset RectangleStage
open Sparse (Word localAction phase execute_phase prepare execute_prepare)
open Conjugated (parity)

def halfWidth (u : ℕ) : ℕ := 599 * u
def wide (u : ℕ) : ℕ := 2 * halfWidth u
def dense (u : ℕ) : ℕ := 1000 * u
def limit (u : ℕ) : ℕ := 400 * u

def halfRows (m u t : ℕ) (side : Bool) : Finset (Fin m) :=
  stripRows m (halfWidth u) (2 * t + side.toNat)

theorem halves_union (m u t : ℕ) :
    halfRows m u t false ∪ halfRows m u t true = stripRows m (wide u) t := by
  ext i
  simp only [halfRows, stripRows, mem_union, mem_filter, mem_univ, true_and,
    Bool.toNat_false, Bool.toNat_true, add_zero, wide, Nat.mul_comm 2 (halfWidth u),
    ← Nat.div_div_eq_div_mul]
  omega

theorem halves_disjoint (m u t : ℕ) :
    Disjoint (halfRows m u t false) (halfRows m u t true) := by
  apply disjoint_left.mpr
  intro i h₀ h₁
  simp [halfRows, stripRows] at h₀ h₁
  omega

def forced {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i j : Fin m) : Bool :=
  Sparse.hit q (wide u) (dense u) 0 i j || Sparse.hit q (wide u) (dense u) 1 i j

def goodCol {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) (j : Fin m) : Prop :=
  (pattern (forced q u) (halfRows m u t false) j).card ≤ limit u ∧
  (pattern (forced q u) (halfRows m u t true) j).card ≤ limit u

instance {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ) (j : Fin m) :
    Decidable (goodCol q u t j) := inferInstanceAs (Decidable (_ ∧ _))

noncomputable def palette {m : ℕ} (u t : ℕ) (side : Bool) : Finset (Finset (Fin m)) :=
  (BinaryMaskCover.exists_cover (halfRows m u t side) (limit u)).choose

theorem palette_spec {m : ℕ} (u t : ℕ) (side : Bool) :
    palette (m := m) u t side ⊆ (halfRows m u t side).powerset ∧
      (palette (m := m) u t side).card ≤ 2 ^ limit u * (2 * (halfRows m u t side).card + 1) ∧
      ∀ forced ⊆ halfRows m u t side, forced.card ≤ limit u → ∀ wanted : Finset (Fin m),
        ∃ a ∈ palette u t side, a ∩ forced = wanted ∩ forced :=
  (BinaryMaskCover.exists_cover (halfRows m u t side) (limit u)).choose_spec

def want {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (side : Bool) :
    Fin m → Fin m → Bool :=
  Sparse.hit q (wide u) (dense u) (if side then 0 else 1)

theorem choose_answer {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ)
    (side : Bool) (j : Fin m) (h : goodCol q u t j) :
    ∃ a ∈ palette u t side,
      a ∩ pattern (forced q u) (halfRows m u t side) j =
        pattern (want q u side) (halfRows m u t side) j ∩
        pattern (forced q u) (halfRows m u t side) j :=
  (palette_spec u t side).2.2 _ (filter_subset _ _) (by cases side <;> first | exact h.1 | exact h.2) _

noncomputable def answer {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ)
    (side : Bool) (j : Fin m) : Finset (Fin m) :=
  if h : goodCol q u t j then (choose_answer q u t side j h).choose else ∅

theorem answer_mem {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ)
    (side : Bool) (j : Fin m) (h : goodCol q u t j) :
    answer q u t side j ∈ palette u t side := by
  simp only [answer, dite_eq_left h]
  exact (choose_answer q u t side j h).choose_spec.1

private theorem answer_agrees {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ)
    (side : Bool) (i j : Fin m) (h : goodCol q u t j) (hi : i ∈ halfRows m u t side)
    (hf : forced q u i j = true) :
    decide (i ∈ answer q u t side j) = want q u side i j := by
  have he := (choose_answer q u t side j h).choose_spec.2
  have : (i ∈ answer q u t side j ∩ pattern (forced q u) (halfRows m u t side) j) ↔
      i ∈ pattern (want q u side) (halfRows m u t side) j ∩
        pattern (forced q u) (halfRows m u t side) j := by
    simp only [answer, dite_eq_left h, he]
  apply Bool.eq_iff_iff.mpr
  simpa only [mem_inter, pattern, mem_filter, hi, hf, and_true, true_and,
    decide_eq_true_eq] using this

noncomputable def masks {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (i j : Fin m) : Bool × Bool :=
  let t := i.val / wide u
  let a := Sparse.hit q (wide u) (dense u) 0 i j
  let b := Sparse.hit q (wide u) (dense u) 1 i j
  if goodCol q u t j then
    if i ∈ halfRows m u t false then
      let v := decide (i ∈ answer q u t false j)
      (if forced q u i j then a else v, v)
    else
      let v := decide (i ∈ answer q u t true j)
      (v, if forced q u i j then b else v)
  else (a, b)

noncomputable def mask {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (s : Bool)
    (i j : Fin m) : Bool :=
  if s then (masks q u i j).2 else (masks q u i j).1

theorem mask_on_half {m : ℕ} (q : Board (Fin m) (Fin m)) (u t : ℕ)
    (s : Bool) (i j : Fin m) (h : goodCol q u t j)
    (hi : i ∈ halfRows m u t (!s)) :
    mask q u s i j = decide (i ∈ answer q u t (!s) j) := by
  have hm : i ∈ stripRows m (wide u) t := by
    rw [← halves_union]
    cases s <;> simp_all
  have ht : i.val / wide u = t := (mem_filter.mp hm).2
  cases s
  · have hnot : i ∉ halfRows m u t false := fun hh => disjoint_left.mp (halves_disjoint m u t) hh hi
    simp [mask, masks, ht, h, hnot]
  · have hh : i ∈ halfRows m u t false := hi
    simp [mask, masks, ht, h, hh]

attribute [local instance] Fintype.decidableForallFintype

private theorem double_localAction : ∀ (p a : Bool) (q : Orbit),
    localAction false p a (localAction false p a q) = q := by decide

private theorem execute_paired_masks {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) (i j : Fin m) :
    let p := parity (i.val / wide u)
    let a := Sparse.hit q (wide u) (dense u) 0 i j
    let b := Sparse.hit q (wide u) (dense u) 1 i j
    localAction false p (mask q u true i j) (localAction false p (mask q u false i j) (q i j)) =
      localAction false p b (localAction false p a (q i j)) := by
  let t := i.val / wide u
  have hm : i ∈ halfRows m u t false ∨ i ∈ halfRows m u t true := by
    rw [← mem_union, halves_union]
    simp [stripRows, t]
  by_cases hg : goodCol q u t j
  · by_cases hf : forced q u i j = true
    · by_cases h₀ : i ∈ halfRows m u t false
      · have ha := answer_agrees q u t false i j hg h₀ hf
        simp [mask, masks, t, hg, hf, h₀, ha, want]
      · have ha := answer_agrees q u t true i j hg (hm.resolve_left h₀) hf
        simp [mask, masks, t, hg, hf, h₀, ha, want]
    · have hf' : forced q u i j = false := Bool.eq_false_iff.mpr hf
      have ha := Bool.or_eq_false_iff.mp hf'
      by_cases h₀ : i ∈ halfRows m u t false <;>
        simp [mask, masks, t, hg, hf', h₀, ha.1, ha.2, double_localAction]
  · simp [mask, masks, t, hg]

noncomputable def route {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ) : Word m :=
  phase false (mask q u false) (wide u) ++ phase false (mask q u true) (wide u) ++
    phase true (Sparse.hit q (wide u) (dense u) 2) (dense u)

theorem execute_route {m : ℕ} (q : Board (Fin m) (Fin m)) (u : ℕ)
    (h : ∀ i j, valid (q i j) = true) :
    execute (route q u) q = fun _ _ => solved := by
  funext i j
  simp only [route, execute_append, execute_phase, execute_paired_masks]
  exact Sparse.localRoute_label _ _ _ (h i j)

theorem forced_rate : ∀ (p r : Bool) (q : Orbit), valid q = true →
    ((univ : Finset (Fin 12)).filter (fun a =>
      let k := Sparse.label p r (Sparse.sample a q)
      Sparse.routeBit 0 k || Sparse.routeBit 1 k)).card = 8 := by decide

end Rubik.Flat.Paired
