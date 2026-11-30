module

public import Rubik.Slotnet61GreedySweep
import Mathlib.Tactic

/-! Allocate the cache and the trial buffers in disjoint address ranges.
An event's stage, first row, and column identify its cache vector. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.IntegerScores.DepthPass

open Cslib.WordRAM

variable {m : ℕ}

def firstRow (e : Entry m) : Fin m :=
  if h : e.rows.Nonempty then e.rows.min' h else e.column

theorem firstRow_mem {e : Entry m} (h : e.rows.Nonempty) : firstRow e ∈ e.rows := by
  unfold firstRow
  rw [dite_eq_left h]
  exact Finset.min'_mem ..

private theorem entry_unique {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    {e f : Entry m} (he : e ∈ entries (gridSelection u W D)) (hf : f ∈ entries (gridSelection u W D))
    (hs : e.stage = f.stage) (hr : firstRow e = firstRow f) (hc : e.column = f.column) :
    e = f := by
  obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
  obtain ⟨c, hc', hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
  let e : Entry m := ⟨b.stage, b.rows, j⟩
  let f : Entry m := ⟨c.stage, c.rows, k⟩
  have hbRow : firstRow e ∈ b.rows := firstRow_mem (gridSelection_valid D hb).1.1
  have hcRow : firstRow e ∈ c.rows := hr.symm ▸ firstRow_mem (gridSelection_valid D hc').1.1
  have heq := gridBlock_eq_of_stage_row hu D (firstRow e) hb hc' hs hbRow hcRow
  subst c
  change j = k at hc
  cases hc
  rfl

def cacheIndex (rank : EvenWires ≃ Fin letters) (e : Entry m) (c : EvenWires) : ℕ :=
  ((e.stage.val * m + (firstRow e).val) * m + e.column.val) * letters + (rank c).val

private theorem extend_lt {a b d n : ℕ} (ha : a < n) (hb : b < d) : a * d + b < n * d :=
  (show a * d + b < (a + 1) * d by rw [Nat.add_mul, Nat.one_mul]; omega).trans_le
    (Nat.mul_le_mul_right _ ha)

theorem cacheIndex_lt (rank : EvenWires ≃ Fin letters) (e : Entry m) (c : EvenWires) :
    cacheIndex rank e c < 61 * m * m * letters :=
  extend_lt (extend_lt (extend_lt e.stage.isLt (firstRow e).isLt) e.column.isLt) (rank c).isLt

private theorem split_index {a b c d base : ℕ} (hb : b < base) (hd : d < base)
    (h : a * base + b = c * base + d) : a = c ∧ b = d := by
  have hbase : 0 < base := by omega
  have hlast := congrArg (· % base) h
  rw [Nat.add_comm (a * base), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
    Nat.add_comm (c * base), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd] at hlast
  have hhead := congrArg (· / base) h
  rw [Nat.add_comm (a * base), Nat.add_mul_div_right _ _ hbase, Nat.div_eq_of_lt hb,
    Nat.add_comm (c * base), Nat.add_mul_div_right _ _ hbase, Nat.div_eq_of_lt hd, Nat.zero_add, Nat.zero_add] at hhead
  exact ⟨hhead, hlast⟩

theorem cacheIndex_distinct {u W : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) :
    CacheDistinct (gridSelection u W D) (fun (e, c) => cacheIndex rank e c) := by
  intro a b ha hb h
  obtain ⟨e, c⟩ := a
  obtain ⟨f, d⟩ := b
  have h₁ := split_index (rank c).isLt (rank d).isLt h
  have h₂ := split_index e.column.isLt f.column.isLt h₁.1
  have h₃ := split_index (firstRow e).isLt (firstRow f).isLt h₂.1
  have he := entry_unique hu D ha hb (Fin.ext h₃.1) (Fin.ext h₃.2) (Fin.ext h₂.2)
  exact Prod.ext he (rank.injective (Fin.ext h₁.2))

def depthCapacity (m : ℕ) : ℕ := 6 * letters * m * letters
def cacheStart (base m : ℕ) : ℕ := base + 4 * m + letters
def selectorStart (base m : ℕ) : ℕ := cacheStart base m + 61 * m * m * letters
def termStart (base m : ℕ) : ℕ := selectorStart base m + m * (2 * depthCapacity m)

def layout (base : ℕ) (rank : EvenWires ≃ Fin letters) : Layout m where
  header := base
  ranks := base + 3 * m
  fixedRanks := base + 4 * m
  terms j := termStart base m + j.val * (4 * depthCapacity m)
  selectors j := selectorStart base m + j.val * (2 * depthCapacity m)
  cache p := cacheStart base m + cacheIndex rank p.1 p.2

def wordLimit (base m : ℕ) : ℕ := termStart base m + (m + 1) * (4 * depthCapacity m) + 4

private theorem slotEnd_le {i stride used endIndex : ℕ} (hu : used ≤ stride) (hi : i < endIndex) :
    i * stride + used ≤ endIndex * stride :=
  (Nat.add_le_add_left hu _).trans_eq (Nat.succ_mul i stride).symm |>.trans (Nat.mul_le_mul_right _ hi)

theorem layout_valid {u W width base : ℕ} (hu : 0 < u) (D : Finset (Fin m))
    (rank : EvenWires ≃ Fin letters) (hfit : Fits width (wordLimit base m)) :
    (layout base rank).Valid (gridSelection u W D) width := by
  let l : Layout m := layout base rank
  let bs := gridSelection u W D
  let cap := depthCapacity m
  let n (j : Fin m) := termCount bs j
  have hn (j : Fin m) : n j * letters ≤ cap := by
    have hh : n j ≤ letters * (6 * m) := by
      unfold n termCount
      rw [trialList_length]
      exact Nat.mul_le_mul_left _ (gridAdjacent_length_le hu D j)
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

end Rubik.Cube.Slotnet61.IntegerScores.DepthPass
