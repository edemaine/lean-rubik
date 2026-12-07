module

public import Rubik.Slotnet61SelectorHeaderWriter
import Mathlib.Tactic

/-! Bounds for the address arithmetic in a generated trial header. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorHeaderWriter

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

private theorem extend_lt {x y n d : ℕ} (hx : x < n) (hy : y < d) :
    x * d + y < n * d :=
  (Nat.add_lt_add_left hy _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hx)

private theorem add_offset_le {i m n slot : ℕ} (hi : i < m) (hn : n ≤ slot) :
    i * slot + n ≤ m * slot :=
  (Nat.add_le_add_left hn _).trans (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi)

theorem space_of_layout {w : ℕ} (p : Parameters) (hd : p.depth < p.m)
    (hCol : p.column < p.m) (hf : p.first < p.m) (hc : p.candidate < letters)
    (hr : p.columnRank < letters) (ht : p.offset < p.terms)
    (hcount : p.terms * letters ≤ depthCapacity p.m)
    (hraw : p.raw + 24 * (p.m * p.m) ≤ p.origin)
    (hword : Fits w (DepthPass.wordLimit p.origin p.m)) : Space w p := by
  have hcs : cacheStart p.origin p.m ≤ DepthPass.wordLimit p.origin p.m := by
    unfold DepthPass.wordLimit termStart selectorStart
    omega
  have hss : selectorStart p.origin p.m ≤ DepthPass.wordLimit p.origin p.m := by
    unfold DepthPass.wordLimit termStart
    omega
  have hts : termStart p.origin p.m ≤ DepthPass.wordLimit p.origin p.m := by
    unfold DepthPass.wordLimit
    omega
  have hcap : p.trial ≤ (depthCapacity p.m) := by
    have he := extend_lt hc ht
    rw [Nat.mul_comm p.candidate, Nat.mul_comm letters] at he
    exact he.le.trans hcount
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ha := extend_lt hCol hd
    have hold := extend_lt ha (show 23 < 24 by decide)
    rw [Nat.mul_comm _ 24, Nat.mul_comm (p.m * p.m) 24] at hold
    apply hword.of_le
    unfold Parameters.orbitEnd
    have ho : p.origin ≤ cacheStart p.origin p.m := by unfold cacheStart; omega
    change p.raw + 24 * (p.column * p.m + p.depth) + 23 ≤ _
    change p.raw + 24 * (p.m * p.m) ≤ p.origin at hraw
    omega
  · have hi := extend_lt (extend_lt (extend_lt p.stage.isLt hf) hCol) hr
    apply hword.of_le
    unfold Parameters.cache
    have hb : cacheStart p.origin p.m + 61 * p.m * p.m * letters = selectorStart p.origin p.m := rfl
    omega
  · have h := add_offset_le hd (Nat.mul_le_mul_left 4 hcap)
    apply hword.of_le
    unfold Parameters.termBase
    have h₁ : p.m * (4 * depthCapacity p.m) ≤ (p.m + 1) * (4 * depthCapacity p.m) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have he : termStart p.origin p.m + (p.m + 1) * (4 * (depthCapacity p.m)) + 4 = DepthPass.wordLimit p.origin p.m := rfl
    omega
  · have h := add_offset_le hd (Nat.mul_le_mul_left 2 hcap)
    apply hword.of_le
    unfold Parameters.selectorBase
    have he : selectorStart p.origin p.m + p.m * (2 * (depthCapacity p.m)) = termStart p.origin p.m := rfl
    omega
  · apply hword.of_le
    apply le_trans _ hcs
    unfold Parameters.choice cacheStart
    split <;> omega

def termStartFor (cfg : Config) (origin m : ℕ) : ℕ :=
  selectorStart origin m + m * (2 * cfg.capacity m)

def wordLimitFor (cfg : Config) (origin m : ℕ) : ℕ :=
  termStartFor cfg origin m + (m + 1) * (4 * cfg.capacity m) + 4

theorem space_of_layoutFor (cfg : Config) {w : ℕ} (p : Parameters) (hd : p.depth < p.m)
    (hCol : p.column < p.m) (hf : p.first < p.m) (hc : p.candidate < letters)
    (hr : p.columnRank < letters) (ht : p.offset < p.terms)
    (hcount : p.terms * letters ≤ cfg.capacity p.m)
    (hraw : p.raw + 24 * (p.m * p.m) ≤ p.origin)
    (hword : Fits w (wordLimitFor cfg p.origin p.m)) : SpaceFor cfg w p := by
  have hcs : cacheStart p.origin p.m ≤ wordLimitFor cfg p.origin p.m := by
    unfold wordLimitFor termStartFor selectorStart
    omega
  have hss : selectorStart p.origin p.m ≤ wordLimitFor cfg p.origin p.m := by
    unfold wordLimitFor termStartFor
    omega
  have hts : termStartFor cfg p.origin p.m ≤ wordLimitFor cfg p.origin p.m := by
    unfold wordLimitFor
    omega
  have hcap : p.trial ≤ (cfg.capacity p.m) := by
    have he := extend_lt hc ht
    rw [Nat.mul_comm p.candidate, Nat.mul_comm letters] at he
    exact he.le.trans hcount
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have ha := extend_lt hCol hd
    have hold := extend_lt ha (show 23 < 24 by decide)
    rw [Nat.mul_comm _ 24, Nat.mul_comm (p.m * p.m) 24] at hold
    apply hword.of_le
    unfold Parameters.orbitEnd
    have ho : p.origin ≤ cacheStart p.origin p.m := by unfold cacheStart; omega
    change p.raw + 24 * (p.column * p.m + p.depth) + 23 ≤ _
    change p.raw + 24 * (p.m * p.m) ≤ p.origin at hraw
    omega
  · have hi := extend_lt (extend_lt (extend_lt p.stage.isLt hf) hCol) hr
    apply hword.of_le
    unfold Parameters.cache
    have hb : cacheStart p.origin p.m + 61 * p.m * p.m * letters = selectorStart p.origin p.m := rfl
    omega
  · have h := add_offset_le hd (Nat.mul_le_mul_left 4 hcap)
    apply hword.of_le
    unfold Parameters.termBaseFor
    change termStartFor cfg p.origin p.m + p.depth * (4 * cfg.capacity p.m) + 4 * p.trial ≤ _
    have h₁ : p.m * (4 * cfg.capacity p.m) ≤ (p.m + 1) * (4 * cfg.capacity p.m) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have he : termStartFor cfg p.origin p.m + (p.m + 1) * (4 * (cfg.capacity p.m)) + 4 = wordLimitFor cfg p.origin p.m := rfl
    omega
  · have h := add_offset_le hd (Nat.mul_le_mul_left 2 hcap)
    apply hword.of_le
    unfold Parameters.selectorBaseFor
    have he : selectorStart p.origin p.m + p.m * (2 * (cfg.capacity p.m)) = termStartFor cfg p.origin p.m := rfl
    omega
  · apply hword.of_le
    apply le_trans _ hcs
    unfold Parameters.choice cacheStart
    split <;> omega

end Rubik.Cube.Slotnet61.SelectorHeaderWriter
