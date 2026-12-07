module

public import Rubik.Slotnet61LookaheadSweep
public import Rubik.Slotnet61SelectorLayout
public import Rubik.Slotnet61SelectorHeaderWriter
import all Rubik.Slotnet61SelectorLayout
import Mathlib.Tactic

/-! Reserve an interval per depth for the trial and selector records. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.SelectorLayout

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

variable {m : ℕ}

private theorem entry_unique {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    {e f : Entry m} (he : e ∈ entries (blocks u W D)) (hf : f ∈ entries (blocks u W D))
    (hs : e.stage = f.stage) (hr : firstRow e = firstRow f) (hc : e.column = f.column) :
    e = f := by
  obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
  obtain ⟨c, hc', hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  let e : Entry m := ⟨b.stage, b.rows, j⟩
  let f : Entry m := ⟨c.stage, c.rows, k⟩
  have hbRow : firstRow e ∈ b.rows := firstRow_mem (Finset.card_pos.mp (gridSelection_valid_for D hb).1.1)
  have hcRow : firstRow e ∈ c.rows := hr.symm ▸ firstRow_mem (Finset.card_pos.mp (gridSelection_valid_for D hc').1.1)
  have heq := gridBlock_eq_of_stage_rowFor selectionStages (fun i => blockWidth i u)
    (fun i => width_positive i hu) selectionStages_nodup D (firstRow e) hb hc' hs hbRow hcRow
  subst c
  change j = k at hc
  cases hc
  rfl

theorem cacheIndex_distinct {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) :
    CacheDistinct (blocks u W D) (fun (e, c) => cacheIndex rank e c) := by
  intro a b ha hb h
  obtain ⟨e, c⟩ := a
  obtain ⟨f, d⟩ := b
  have h₁ := split_index (rank c).isLt (rank d).isLt h
  have h₂ := split_index e.column.isLt f.column.isLt h₁.1
  have h₃ := split_index (firstRow e).isLt (firstRow f).isLt h₂.1
  have he := entry_unique hu D ha hb (Fin.ext h₃.1) (Fin.ext h₃.2) (Fin.ext h₂.2)
  exact Prod.ext he (rank.injective (Fin.ext h₁.2))

def depthCapacity (m : ℕ) : ℕ := 122 * letters * m * letters
def termStart (base m : ℕ) : ℕ := selectorStart base m + m * (2 * depthCapacity m)

def layout (base : ℕ) (rank : EvenWires ≃ Fin letters) : Layout m where
  header := base
  ranks := base + 3 * m
  fixedRanks := base + 4 * m
  terms j := termStart base m + j.val * (4 * depthCapacity m)
  selectors j := selectorStart base m + j.val * (2 * depthCapacity m)
  cache p := cacheStart base m + cacheIndex rank p.1 p.2

def wordLimit (base m : ℕ) : ℕ := termStart base m + (m + 1) * (4 * depthCapacity m) + 4

theorem layout_valid {u W width base : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) (hfit : Fits width (wordLimit base m)) :
    (layout base rank).Valid (blocks u W D) width := by
  let l : Layout m := layout base rank
  let bs := blocks u W D
  let cap := depthCapacity m
  let n (j : Fin m) := termCount bs j
  have hn (j : Fin m) : n j * letters ≤ cap := by
    have hh : n j ≤ letters * (122 * m) := by
      unfold n termCount
      rw [trialList_length]
      exact Nat.mul_le_mul_left _ (Scores.adjacent_length_le hu D j)
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by unfold cap depthCapacity; ring)
  have hsel (j : Fin m) : l.selectors j + 2 * (n j * letters) ≤ termStart base m := by
    change selectorStart base m + j.val * (2 * cap) + 2 * (n j * letters) ≤
      selectorStart base m + m * (2 * cap)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (slotEnd_le (Nat.mul_le_mul_left 2 (hn j)) j.isLt) _
  have hterm (j : Fin m) : l.terms j + 4 * (n j * letters) + 4 ≤ wordLimit base m := by
    change termStart base m + j.val * (4 * cap) + 4 * (n j * letters) + 4 ≤
      termStart base m + (m + 1) * (4 * cap) + 4
    rw [Nat.add_assoc (termStart base m) _ _]
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (slotEnd_le (Nat.mul_le_mul_left 4 (hn j)) (j.isLt.trans (Nat.lt_succ_self _))) _) _
  have hbase : base + 4 * m + letters ≤ wordLimit base m := by
    unfold wordLimit termStart selectorStart cacheStart
    omega
  have hq : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
  change l.Valid bs width
  constructor
  · rfl
  · change base + 3 * m + m ≤ base + 4 * m
    omega
  · intro ec
    change cacheStart base m ≤ cacheStart base m + cacheIndex rank ec.1 ec.2
    exact Nat.le_add_right ..
  · intro j ec
    change cacheStart base m + cacheIndex rank ec.1 ec.2 <
      cacheStart base m + 61 * m * m * letters + j.val * (2 * cap)
    have h := cacheIndex_lt rank ec.1 ec.2
    omega
  · intro j
    change cacheStart base m ≤ cacheStart base m + 61 * m * m * letters + j.val * (2 * cap)
    omega
  · intro j k
    exact (hsel j).trans (by change termStart base m ≤ termStart base m + k.val * (4 * cap); omega)
  · intro j k hj
    change termStart base m + j.val * (4 * cap) + 4 * (n j * letters) ≤
      termStart base m + k.val * (4 * cap)
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (slotEnd_le (Nat.mul_le_mul_left 4 (hn j)) hj) _
  · intro a b ha hb he
    exact cacheIndex_distinct hu D rank ha hb (Nat.add_left_cancel he)
  · exact hfit.of_le (by change base + 3 * m ≤ _; omega)
  · exact hfit.of_le (by change base + 3 * m + m ≤ _; omega)
  · intro j
    exact hfit.of_le (le_trans (show n j * letters ≤ l.terms j + 4 * (n j * letters) + 4 by omega) (hterm j))
  · intro j
    have h := Nat.le_mul_of_pos_right (n j) hq
    exact hfit.of_le (le_trans (show 4 * n j ≤ l.terms j + 4 * (n j * letters) + 4 by omega) (hterm j))
  · intro j
    simpa only [DepthSelection.termBase, Nat.mul_assoc] using hfit.of_le (hterm j)
  · exact hfit.of_le (by omega)

def layoutWordsConstant : ℕ := 61 * letters + 732 * letters ^ 2 + letters + 8

theorem wordLimit_le (base m : ℕ) : wordLimit base m ≤ base + layoutWordsConstant * (m + 1) ^ 2 := by
  have hm : m ≤ m + 1 := Nat.le_succ _
  have hp : 1 ≤ m + 1 := Nat.succ_pos _
  have hsq := Nat.mul_le_mul hm hm
  have hmix := Nat.mul_le_mul_left (m + 1) hm
  have hs : 1 ≤ (m + 1) * (m + 1) := Nat.mul_pos hp hp
  have hl : m ≤ (m + 1) * (m + 1) := hm.trans (Nat.le_mul_of_pos_right _ hp)
  calc
    wordLimit base m =
      base + (4 * m + (letters + 4)) +
        ((61 * letters + 244 * letters ^ 2) * (m * m) + 488 * letters ^ 2 * ((m + 1) * m)) := by
      unfold wordLimit termStart selectorStart cacheStart depthCapacity
      ring
    _ ≤ base + (4 * ((m + 1) * (m + 1)) + (letters + 4) * ((m + 1) * (m + 1))) +
        ((61 * letters + 244 * letters ^ 2) * ((m + 1) * (m + 1)) +
          488 * letters ^ 2 * ((m + 1) * (m + 1))) := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add
        (Nat.mul_le_mul_left _ hl) (Nat.le_mul_of_pos_right _ hs)) _) (Nat.add_le_add
        (Nat.mul_le_mul_left _ hsq) (Nat.mul_le_mul_left _ hmix))
    _ = _ := by unfold layoutWordsConstant; ring

/-- The selector uses a separate rare-bit table. The layout reuses
the same cache addressing as the physical solver. -/
def config : SelectorHeaderWriter.Config :=
  ⟨depthCapacity, Scores.on, Scores.den, Scores.unset⟩

end Rubik.Cube.Slotnet61.Lookahead.SelectorLayout
