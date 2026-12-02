module

public import Rubik.Slotnet61LookaheadRootCertificate
public import Rubik.Slotnet61LookaheadTailCount
import Mathlib.Tactic

/-! Join independently checked consecutive prefix windows. The checker
uses ordinary natural arithmetic, so its generated equality proofs can
be checked by the kernel in a memory-bounded build. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Finset PackedDigits

def checkPrefixWindow (valid start : Nat) (rows : List PrefixRoot) : Bool :=
  (rows.zipIdx start).all fun (root, i) =>
    if hi : i < firstPacketSize then root.check ⟨i, hi⟩ valid else false

theorem checkPrefixWindow_append (valid start : Nat) (a b : List PrefixRoot) :
    checkPrefixWindow valid start (a ++ b) =
      (checkPrefixWindow valid start a && checkPrefixWindow valid (start + a.length) b) := by
  simp [checkPrefixWindow, List.zipIdx_append]

theorem checkPrefixWindow_get (valid start : Nat) (rows : List PrefixRoot)
    (checked : checkPrefixWindow valid start rows = true)
    (i : Fin rows.length) (hi : start + i.val < firstPacketSize) :
    rows[i.val].check ⟨start + i.val, hi⟩ valid = true := by
  have hz : i.val < (rows.zipIdx start).length := by simp
  have hh := List.all_eq_true.mp checked _ (List.getElem_mem hz)
  simpa [List.getElem_zipIdx, hi, Nat.add_comm] using hh

def firstWindow (valid : Nat) (rows : List PrefixRoot) : Nat :=
  (rows.map (fun r => r.firstVector valid)).sum

def tailWindow (valid : Nat) (rows : List PrefixRoot) : Nat :=
  (rows.map (fun r => r.tailHistogram valid)).sum

theorem firstWindow_append (valid : Nat) (a b : List PrefixRoot) :
    firstWindow valid (a ++ b) = firstWindow valid a + firstWindow valid b := by
  simp [firstWindow]

theorem tailWindow_append (valid : Nat) (a b : List PrefixRoot) :
    tailWindow valid (a ++ b) = tailWindow valid a + tailWindow valid b := by
  simp [tailWindow]

def windowRoots (rows : List PrefixRoot) (hlen : rows.length = firstPacketSize)
    (x : FirstMask) : PrefixRoot :=
  rows[x.val]'((x.cast hlen.symm).isLt)

theorem windowRoots_checked (valid : Nat) (rows : List PrefixRoot)
    (hlen : rows.length = firstPacketSize) (checked : checkPrefixWindow valid 0 rows = true)
    (x : FirstMask) : (windowRoots rows hlen x).check x valid = true := by
  simpa [windowRoots] using checkPrefixWindow_get valid 0 rows checked (x.cast hlen.symm)
    (by simp)

private theorem windowRoots_map (rows : List PrefixRoot) (hlen : rows.length = firstPacketSize) :
    (List.finRange firstPacketSize).map (windowRoots rows hlen) = rows := by
  apply List.ext_getElem
  · simp [hlen]
  intro i hi hj
  simp only [List.getElem_map, List.getElem_finRange]
  rfl

theorem windowRoots_first (valid : Nat) (rows : List PrefixRoot)
    (hlen : rows.length = firstPacketSize) :
    prefixFirstVector (windowRoots rows hlen) valid = firstWindow valid rows := by
  unfold prefixFirstVector firstWindow
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun rs : List PrefixRoot => (rs.map (fun r => r.firstVector valid)).sum)
      (windowRoots_map rows hlen)

theorem windowRoots_tail (valid : Nat) (rows : List PrefixRoot)
    (hlen : rows.length = firstPacketSize) :
    prefixHistogram (windowRoots rows hlen) valid = tailWindow valid rows := by
  unfold prefixHistogram tailWindow
  simpa only [List.map_map, Function.comp_def] using
    congrArg (fun rs : List PrefixRoot => (rs.map (fun r => r.tailHistogram valid)).sum)
      (windowRoots_map rows hlen)

/-- Turn the checked prefix and suffix censuses into rates for the selected policy. -/
theorem prefixWindowsRates
    (valid : Nat) (rows : List PrefixRoot) (hlen : rows.length = firstPacketSize)
    (hv : ∀ i, valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8))
    (checked : checkPrefixWindow valid 0 rows = true)
    (second : Palette → List Nat) (hs : ∀ j, secondPacketCheck j.val (second j) = true)
    {bits : Nat} (planes : Fin bits → Nat)
    (hmass : ∀ h : CoarseTail, digit 32 (tailLane h).val (tailWindow valid rows) =
      ∑ b : Fin bits, if (planes b).testBit h.val then 2 ^ b.val else 0)
    (hfirst : ∀ i : Fin 61, i.val < 31 → (jointParameters i).limit < (jointParameters i).width →
      digit 64 i.val (firstWindow valid rows) ≤ (jointParameters i).numerator)
    (htail : ∀ i : Fin 61, 31 ≤ i.val → (jointParameters i).limit < (jointParameters i).width →
      weightedTailCount second (i.val - 31) (jointParameters i).complement planes ≤
        (jointParameters i).numerator) :
    let p := prefixPolicy (windowRoots rows hlen) valid
      (fun h => by rw [hv, tailLane_weight]; decide) (windowRoots_checked valid rows hlen checked) second hs
    @CertifiedRates jointBudget _ p.cover.table.policy := by
  dsimp only
  apply JointCover.certifiedRates
  · intro i hi active
    have he : prefixComplement ⟨i.val, hi⟩ = (jointParameters i).complement := rfl
    rw [prefixPolicy_first_rectangle _ _ hv, ← he]
    change (∑ x, (windowRoots rows hlen x).firstCount valid
      (⟨i.val, hi⟩ : PrefixStage).val (prefixComplement ⟨i.val, hi⟩)) ≤ _
    rw [← prefixFirstVector_digit _ _ hv ⟨i.val, hi⟩, windowRoots_first]
    exact hfirst i hi active
  · intro i hi active
    rw [prefixPolicy_tail_rectangle _ _ hv, windowRoots_tail]
    exact ((JointTable.weightedTailCount_eq _ (i.val - 31) (jointParameters i).complement
      planes (fun h => digit 32 (tailLane h).val (tailWindow valid rows)) hmass).symm.le).trans
        (htail i hi active)

end Rubik.Cube.Slotnet61.Lookahead
