module

public import Rubik.CenterStripRAM
public meta import Rubik.Physical61Routing
import Mathlib.Tactic

/-! Row-major orbit colors are sufficient input to every permnet61 strip. -/

@[expose] public section

namespace Rubik.Cube.CenterPlanRAM

open Network Cslib.WordRAM

private theorem maskFromLayers_target {S : Type*} [BEq S] [LawfulBEq S] [Hashable S]
    (stages : List (Equiv.Perm S)) (target : S) :
    maskFromLayers stages (coverageLayers stages target) target =
      List.replicate stages.length false := by
  induction stages with
  | nil => rfl
  | cons stage stages ih =>
    have h : target ∈ coverage stages target :=
      (mem_coverage stages target target).mpr ⟨[], List.nil_sublist stages, rfl⟩
    have htest : ((coverageLayers stages target).headD ∅).contains target = true := by
      rw [coverageLayers_head]
      exact Std.HashSet.contains_iff_mem.mpr h
    simp only [maskFromLayers, coverageLayers, List.drop_succ_cons, List.drop_zero, htest,
      Bool.not_true, Bool.false_eq_true, ite_false, ih, List.length_cons, List.replicate_succ]

private theorem runMask_skip_all {S : Type*} (stages : List (Equiv.Perm S)) (q : S) :
    runMask stages (List.replicate stages.length false) q = q := by
  induction stages with
  | nil => rfl
  | cons stage stages ih =>
    simp only [runMask, List.length_cons, List.replicate_succ, List.drop_succ_cons, List.drop_zero,
      List.headD_cons, Bool.false_eq_true, ite_false, ih]

private theorem splitMask_target {n m : ℕ} {C : Type*} (target : Fin (n + m) → C)
    (flag : C → Bool) (stages : List (List (Fin (n + m) × Fin (n + m))))
    (leftMask : (Fin n → C) → List Bool) (rightMask : (Fin m → C) → List Bool) :
    splitMask target flag stages leftMask rightMask target =
      List.replicate stages.length false ++ leftMask (target ∘ Fin.castAdd m) ++
        rightMask (target ∘ Fin.natAdd n) := by
  have hbits : binaryMask flag stages (pack (flag ∘ target)) target =
      List.replicate stages.length false := by
    simp only [binaryMask, maskFromLayers_target, bitNetwork, List.length_map]
  have hrun : runMask (colorNetwork stages) (List.replicate stages.length false) target =
      target := by
    have hlen : (colorNetwork (C := C) stages).length = stages.length := List.length_map _
    rw [← hlen, runMask_skip_all]
  simp only [splitMask, hbits, hrun]

theorem solved_mask (t : ℕ) : (physical61Mask orbitTarget)[t]?.getD false = false := by
  have hol : orbitTarget ∘ Fin.castAdd 16 = pairTarget 0 1 := by
    funext i
    simp [orbitTarget]
  have hor : orbitTarget ∘ Fin.natAdd 8 = tailTarget := by
    funext i
    simp [orbitTarget]
  have htl : tailTarget ∘ Fin.castAdd 8 = pairTarget 2 3 := by
    funext i
    simp [tailTarget]
  have htr : tailTarget ∘ Fin.natAdd 8 = pairTarget 4 5 := by
    funext i
    rw [Function.comp_apply, tailTarget, Fin.addCases_right]
  have h : physical61Mask orbitTarget = List.replicate 61 false := by
    simp only [physical61Mask, physical61TailMask, pairMask, splitMask_target, hol, hor, htl, htr,
      List.append_nil, List.replicate_append_replicate]
    rfl
  rw [h, List.getElem?_replicate]
  split <;> rfl

/-- Store solved colors in diagonal slots, which have no scheduled moves. -/
def cellColors {m : ℕ} (q : State m) (i j : Fin m) : Fin 24 → Color :=
  if i = j then orbitTarget else faceIndex ∘ orbitColor i.succ j.succ q

def orbitColors {m : ℕ} (q : State m) (p : ℕ) : Fin 24 → Color :=
  if h : p < m * m then
    cellColors q ⟨p / m, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (by rintro rfl; simp at h))).mpr h⟩
      ⟨p % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩
  else orbitTarget

theorem orbitColors_eq {m : ℕ} (q : State m) (i j : Fin m) :
    orbitColors q (i.val * m + j.val) = cellColors q i j := by
  have hm : 0 < m := j.pos
  have h : i.val * m + j.val < m * m :=
    (show i.val * m + j.val < (i.val + 1) * m by rw [Nat.add_mul, Nat.one_mul]; omega).trans_le
      (Nat.mul_le_mul_right _ i.isLt)
  simp only [orbitColors, dite_eq_left h]
  congr 1
  · apply Fin.ext
    dsimp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]
  · apply Fin.ext
    dsimp
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]

def InputColors {m : ℕ} (base : ℕ) (q : State m) (mem : ℕ → ℕ) : Prop :=
  ∀ p < m * m, ∀ k : Fin 24, mem (base + 24 * p + k.val) = (orbitColors q p k).val

theorem cellColors_reorders {m : ℕ} (scramble : List (Move m)) (i j : Fin m) :
    Reorders orbitTarget (cellColors (execute scramble solved) i j) := by
  by_cases h : i = j
  · simp only [cellColors, h, ite_true]
    exact ⟨1, rfl⟩
  · obtain ⟨p, hp⟩ := orbitColor_reordered i.succ j.succ scramble
    refine ⟨p, ?_⟩
    rw [cellColors, ite_eq_right h, hp, ← labeled_solved_orbit i.succ j.succ]
    rfl

theorem orbitColors_reorders {m : ℕ} (scramble : List (Move m)) (p : ℕ) :
    Reorders orbitTarget (orbitColors (execute scramble solved) p) := by
  unfold orbitColors
  split
  · apply cellColors_reorders
  · exact ⟨1, rfl⟩

theorem cellColors_mask {m : ℕ} (q : State m) (i j : Fin m) (t : ℕ) :
    (physical61Mask (cellColors q i j))[t]?.getD false = permnet61Mask q t i j := by
  by_cases h : i = j
  · simp [cellColors, permnet61Mask, h, solved_mask]
  · simp [cellColors, permnet61Mask, h]

def layout (m w t strip colors masks table : ℕ) : Permnet61StripRAM.Layout :=
  let h := SortedCenterPlan.height m w strip
  ⟨h, m, colors + 24 * (w * strip * m), masks, table, t, stripWordWidth m h⟩

theorem layout_end {m w t strip colors masks table : ℕ} (hs : strip ≤ m / w)
    (_hw : 0 < w) :
    (layout m w t strip colors masks table).colors +
        24 * (layout m w t strip colors masks table).count ≤ colors + 24 * (m * m) := by
  have hb : w * strip ≤ m :=
    (Nat.mul_le_mul_left _ hs).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
  have hh : SortedCenterPlan.height m w strip ≤ m - w * strip := min_le_right _ _
  unfold layout Permnet61StripRAM.Layout.count
  dsimp
  rw [Nat.add_assoc, ← Nat.mul_add, ← Nat.add_mul]
  gcongr
  omega

theorem input_strip {m w t strip colors masks table : ℕ} {q : State m} {mem : ℕ → ℕ}
    (hc : InputColors colors q mem) (hs : strip ≤ m / w) (hw : 0 < w) :
    let l := layout m w t strip colors masks table
    let localColors := fun j => orbitColors q (w * strip * m + j)
    ∀ j < l.count, ∀ k : Fin 24, mem (l.colors + 24 * j + k.val) = (localColors j k).val := by
  intro l localColors j hj k
  change mem (colors + 24 * (w * strip * m) + 24 * j + k.val) = _
  rw [Nat.add_assoc colors, ← Nat.mul_add]
  apply hc
  have he := layout_end (t := t) (colors := colors) (masks := masks) (table := table) hs hw
  change colors + 24 * (w * strip * m) + 24 * l.count ≤ _ at he
  omega

theorem strip_mask {m w t strip colors masks table : ℕ} (q : State m) :
    let l := layout m w t strip colors masks table
    Permnet61StripRAM.stageMask l (fun j => orbitColors q (w * strip * m + j)) =
      fun a j => permnet61Mask q t (SortedCenterPlan.rows m w strip a) j := by
  intro l
  funext a j
  change Fin (SortedCenterPlan.height m w strip) at a
  change Fin m at j
  unfold Permnet61StripRAM.stageMask
  have hr : (SortedCenterPlan.rows m w strip a).val = w * strip + a.val := rfl
  change (physical61Mask (orbitColors q (w * strip * m + (a.val * m + j.val))))[t]?.getD false = _
  rw [← Nat.add_assoc, ← Nat.add_mul, ← hr, orbitColors_eq, cellColors_mask]

end Rubik.Cube.CenterPlanRAM
