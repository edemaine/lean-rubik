module

public import Rubik.IndexedCopyRAM
public import Rubik.OddWholeCube
public import Rubik.CenterPlanInput
import Mathlib.Tactic

/-! Add the solved dummy row and column used by the odd-cube grid plan. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.OddPaddingRAM

open Cslib.WordRAM Rubik.Network

private theorem collapse_speffz {m : ℕ} (i j : Fin m) (k : Fin 24) :
    Odd.collapseSticker (speffz i.castSucc.succ j.castSucc.succ k) = Odd.includeSticker (speffz i.succ j.succ k) := by
  have hzero (b : Bool) : Odd.collapseCoord ((0 : Fin (m + 2)), b) = some ((0 : Fin (m + 1)), b) :=
    Odd.collapseCoord_cast 0 b
  apply Subtype.ext
  fin_cases k <;> simp [speffz, speffzFace, faceSticker, upFace, leftFace, frontFace,
    rightFace, backFace, downFace, reflect, Odd.collapseSticker, Odd.collapseSlot, Odd.includeSticker,
    Odd.includeSlot, ← Fin.castSucc_succ, hzero]

def side (m : ℕ) := m + 1

def count (m : ℕ) := 24 * (side m * side m)

def readAddress (m default index : ℕ) : ℕ :=
  let j := index / 24
  let row := j / side m
  let col := j % side m
  if row < m ∧ col < m then 24 * (row * m + col) + index % 24
  else default + index % 24

def addresses (m default : ℕ) : List ℕ :=
  (List.range (count m)).map (readAddress m default)

theorem addresses_length (m default : ℕ) : (addresses m default).length = count m := by
  simp [addresses]

private theorem index_lt {m : ℕ} (i j : Fin m) : i.val * m + j.val < m * m :=
  (show i.val * m + j.val < (i.val + 1) * m by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left j.isLt _).trans_le (Nat.mul_le_mul_right _ i.isLt)

private theorem extract_cell {m j : ℕ} (hp : j < m * m) :
    0 < m ∧ j / m < m ∧ j % m < m := by
  have hm : 0 < m := by by_contra! h; simp [show m = 0 by omega] at hp
  exact ⟨hm, (Nat.div_lt_iff_lt_mul hm).mpr hp, Nat.mod_lt _ hm⟩

private theorem cell_eq {m : ℕ} (q : Odd.State m)
    (h : ∀ d : Fin (m + 1), ∀ s : Odd.Sticker m, d ≠ 0 → Odd.LocalSticker d s → q s = Odd.solved s)
    (hm : 0 < m) (i j : Fin (m + 1)) :
    CenterPlanRAM.cellColors (q ∘ Odd.collapseSticker) i j =
      if ih : i.val < m ∧ j.val < m then CenterPlanRAM.cellColors (Odd.restrict q) ⟨i.val, ih.1⟩ ⟨j.val, ih.2⟩
      else orbitTarget := by
  by_cases hij : i.val < m ∧ j.val < m
  · rw [dite_eq_left hij]
    let a : Fin m := ⟨i.val, hij.1⟩
    let b : Fin m := ⟨j.val, hij.2⟩
    have ha : a.castSucc = i := Fin.ext rfl
    have hb : b.castSucc = j := Fin.ext rfl
    change _ = CenterPlanRAM.cellColors (Odd.restrict q) a b
    rw [← ha, ← hb]
    unfold CenterPlanRAM.cellColors
    by_cases he : a = b
    · simp [he]
    · rw [ite_eq_right (fun h => he (Fin.castSucc_injective _ h)), ite_eq_right he]
      funext k
      exact congrArg (faceIndex ∘ q) (collapse_speffz a b k)
  · rw [dite_eq_right hij, CenterPlanRAM.cellColors]
    split
    · rfl
    · rw [← labeled_solved_orbit i.succ j.succ]
      funext k
      apply congrArg faceIndex
      let s := speffz i.succ j.succ k
      have hp : ∃ t : Fin (m + 1), DepthsIn (fun x => x = 0 ∨ x = t.succ ∨ x = Fin.last (m + 1)) s := by
        have ht : m ≤ i.val ∨ m ≤ j.val := by omega
        rcases ht with hi | hj
        · have hi' : i = Fin.last m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) hi)
          subst i
          exact ⟨j, fun ax => (Odd.speffz_depths _ _ k ax).imp_right Or.symm⟩
        · have hj' : j = Fin.last m := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) hj)
          subst j
          exact ⟨i, Odd.speffz_depths _ _ k⟩
      obtain ⟨t, ht⟩ := hp
      obtain ⟨d, hd, hs⟩ := Odd.collapse_local_at hm t s ht
      exact h d (Odd.collapseSticker s) hd hs

theorem exec {m w pad ptr out : ℕ} (hm : 0 < m) (q : Odd.State m) (x : Data 8)
    (hr : IndexedCopyRAM.Registers x ptr out (count m)) (hc : x.regs IndexedCopyRAM.cursor = 0)
    (hdesc : Block.HoldsList ptr (addresses m pad) x.mem) (hptr : ptr + count m ≤ out)
    (hinput : 24 * (m * m) ≤ out) (hpad : pad + 24 ≤ out) (hspace : Fits w (out + count m))
    (hsmall : Fits w 6) (hraw : CenterPlanRAM.InputColors 0 (Odd.restrict q) x.mem)
    (hdefault : ∀ k : Fin 24, x.mem (pad + k.val) = (orbitTarget k).val)
    (hfixed : ∀ d : Fin (m + 1), ∀ s : Odd.Sticker m, d ≠ 0 → Odd.LocalSticker d s → q s = Odd.solved s) :
    ∃ y, ExecWithin w IndexedCopyRAM.code x y (8 * count m + 2) ∧
      CenterPlanRAM.InputColors out (q ∘ Odd.collapseSticker) y.mem ∧
      ∀ a, a < out ∨ out + count m ≤ a → y.mem a = x.mem a := by
  have hread (a : ℕ) (ha : a ∈ addresses m pad) : a < out ∧ Fits w (x.mem a) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    let j := i / 24
    let k : Fin 24 := ⟨i % 24, Nat.mod_lt _ (by decide)⟩
    change (if j / side m < m ∧ j % side m < m then 24 * (j / side m * m + j % side m) + k.val else pad + k.val) < out ∧ _
    split <;> rename_i h
    · let r : Fin m := ⟨j / side m, h.1⟩
      let c : Fin m := ⟨j % side m, h.2⟩
      have hj := index_lt r c
      change 24 * (r.val * m + c.val) + k.val < out ∧ Fits w (x.mem (readAddress m pad i))
      refine ⟨by have := k.isLt; omega, ?_⟩
      unfold readAddress
      rw [ite_eq_left h]
      have he := hraw _ hj k
      simp only [Nat.zero_add] at he
      rw [he]
      exact hsmall.of_le (Fin.isLt _).le
    · refine ⟨by have := k.isLt; omega, ?_⟩
      unfold readAddress
      rw [ite_eq_right h, hdefault k]
      exact hsmall.of_le (Fin.isLt _).le
  have hl := addresses_length m pad
  obtain ⟨y, hy, hmem, hframe⟩ := IndexedCopyRAM.exec (addresses m pad) x (by rwa [hl]) hc hdesc
    (by simpa only [hl] using hptr) (fun a ha => (hread a ha).1) (fun a ha => (hread a ha).2)
    (by simpa only [hl] using hspace)
  refine ⟨y, by simpa only [hl] using hy, ?_, ?_⟩
  · intro j hj k
    let i := 24 * j + k.val
    have hi : i < count m := by unfold i count side; have := k.isLt; omega
    have hi' : i < ((addresses m pad).map x.mem).length := by rwa [List.length_map, hl]
    have hgot := hmem.get i hi'
    rw [List.getElem_map] at hgot
    simp only [addresses, List.getElem_map, List.getElem_range] at hgot
    rw [Nat.add_assoc]
    change y.mem (out + i) = _
    rw [hgot]
    have hd : i / 24 = j := by
      unfold i
      rw [Nat.add_comm, Nat.mul_comm 24, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt k.isLt, zero_add]
    have hk : i % 24 = k.val := by
      unfold i
      rw [Nat.add_comm, Nat.mul_comm 24, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    obtain ⟨_, hr', hc'⟩ := extract_cell hj
    let r : Fin (side m) := ⟨j / side m, hr'⟩
    let c : Fin (side m) := ⟨j % side m, hc'⟩
    rw [CenterPlanRAM.orbitColors, dite_eq_left hj]
    change x.mem (readAddress m pad i) = (CenterPlanRAM.cellColors (q ∘ Odd.collapseSticker) r c k).val
    rw [cell_eq q hfixed hm r c]
    simp only [readAddress, hd, hk]
    by_cases h : r.val < m ∧ c.val < m
    · rw [dite_eq_left h, ite_eq_left h]
      let r' : Fin m := ⟨r.val, h.1⟩
      let c' : Fin m := ⟨c.val, h.2⟩
      have hp := index_lt r' c'
      have hRC : CenterPlanRAM.orbitColors (Odd.restrict q) (r'.val * m + c'.val) =
          CenterPlanRAM.cellColors (Odd.restrict q) r' c' := CenterPlanRAM.orbitColors_eq _ _ _
      change x.mem (24 * (r'.val * m + c'.val) + k.val) =
        (CenterPlanRAM.cellColors (Odd.restrict q) r' c' k).val
      simpa only [Nat.zero_add] using (hraw _ hp k).trans (congrArg (fun f => (f k).val) hRC)
    · rw [dite_eq_right h, ite_eq_right h]
      exact hdefault k
  · simpa only [hl] using hframe

end Rubik.Cube.Slotnet61.OddPaddingRAM
