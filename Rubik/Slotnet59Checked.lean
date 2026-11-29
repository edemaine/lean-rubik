module

public import Rubik.Slotnet59Data
import Mathlib.Tactic

/-! Replay the physical options of slotnet59 on the reference cube. -/

@[expose] public section

namespace Rubik.Cube.OneTurnStage

def inSelectedOrbit (s : Sticker 2) : Bool :=
  (List.finRange 24).any fun i => s.val == (speffz (m := 2) 2 1 i).val

/-- Every sticker outside the selected center orbit sees the plain column turn. -/
def checkOutside (t : OneTurnStage) (selected : Bool) : Bool :=
  let actual := eval permutation (batchWord [1] [2] (t.word selected))
  let plain := permutation t.column
  ((Finset.univ.filter fun s =>
    inSelectedOrbit s = false ∧ (actual s).val ≠ (plain s).val).card == 0)

def checkReference (t : OneTurnStage) : Bool :=
  (t.column.2.1.1 == 2) &&
    (t.baseline.all fun move => move.2.1.1 != 2) &&
    (t.switch.all fun move => move.2.1.1 != 2) &&
    t.checkSelected && t.checkOutside false && t.checkOutside true

set_option maxRecDepth 8192 in
theorem outside_action (t : OneTurnStage) (selected : Bool)
    (h : t.checkOutside selected = true) (s : Sticker 2) (hs : inSelectedOrbit s = false) :
    eval permutation (batchWord [1] [2] (t.word selected)) s = permutation t.column s := by
  by_contra hne
  have hm : s ∈ Finset.univ.filter (fun s =>
      inSelectedOrbit s = false ∧
        (eval permutation (batchWord [1] [2] (t.word selected)) s).val ≠
          (permutation t.column s).val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, fun he => hne (Subtype.ext he)⟩
  unfold checkOutside at h
  have hcard := beq_iff_eq.mp h
  rw [Finset.card_eq_zero.mp hcard] at hm
  exact Finset.notMem_empty _ hm

end Rubik.Cube.OneTurnStage

namespace Rubik.Cube.Slotnet59

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem batch0Checked : batch0.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch1Checked : batch1.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch2Checked : batch2.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch3Checked : batch3.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch4Checked : batch4.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch5Checked : batch5.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch6Checked : batch6.all OneTurnStage.checkReference = true := by decide +kernel
private theorem batch7Checked : batch7.all OneTurnStage.checkReference = true := by decide +kernel

theorem reference_checked (t : OneTurnStage) (ht : t ∈ stages) : t.checkReference = true := by
  apply List.all_eq_true.mp _ t ht
  simp only [stages, List.all_append, batch0Checked, batch1Checked, batch2Checked,
    batch3Checked, batch4Checked, batch5Checked, batch6Checked, batch7Checked, Bool.and_self]

theorem reference_selected (t : OneTurnStage) (ht : t ∈ stages) : t.checkSelected = true := by
  have h := reference_checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at h
  exact h.1.1.2

theorem reference_outside (t : OneTurnStage) (ht : t ∈ stages) (selected : Bool) :
    t.checkOutside selected = true := by
  have h := reference_checked t ht
  simp only [OneTurnStage.checkReference, Bool.and_eq_true] at h
  cases selected
  · exact h.1.2
  · exact h.2

private theorem column_word_card : (moved (stages.map OneTurnStage.column)).card = 0 := by
  decide +kernel

/-- Through the complete schedule, the uncompensated column turns cancel. -/
theorem columns_cancel : eval permutation (stages.map OneTurnStage.column) = 1 := by
  apply Equiv.ext
  intro s
  by_contra hne
  have hm := (mem_moved _ s).mpr hne
  rw [Finset.card_eq_zero.mp column_word_card] at hm
  exact Finset.notMem_empty _ hm

end Rubik.Cube.Slotnet59
