module

public import Rubik.Slotnet61LookaheadRouteRAM
public import Rubik.Slotnet61SubstripRAM
import Mathlib.Tactic

/-! Reuse sorted native sub-strip emission for the refined stage words.
Complementing a mask changes which patterns count as sparse, while the
executed moves still use the original physical branches. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.SubstripRAM

open Cslib.WordRAM StripEmission RunEmission

set_option linter.concreteInstances false

variable [BlockBudget]

theorem block_length {m h u : ℕ} (hm : 0 < m) (rows : Fin h ↪ Fin m) (cols : List (Fin m))
    (i : Fin 61) (frame : ℕ) (hlen : h ≤ blockWidth i u)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (keys : List ℕ)
    (hp : keys.Perm (cols.map (stripRecord fun j c => choice c.succ (rows j).succ)))
    (hs : keys.Pairwise (· < ·)) :
    let t := SlotnetColumnFrame.framedStage (refinedStageAt i) frame
    (blockMoves rows t keys).length ≤ cols.length + 404 * (h + 1) +
      208 * (h * 2 ^ (BlockBudget.bits * u) +
        h * (heavies i u (allRows rows) (cols.map Fin.succ) choice).length) + 104 := by
  let t := SlotnetColumnFrame.framedStage (refinedStageAt i) frame
  let pat := visitPatterns i u (allRows rows) (cols.map Fin.succ) choice
  have ht : OneTurnStage.Projection.ReferenceShape t :=
    SlotnetColumnFrame.framedStage_shape _ _
      (OneTurnStage.Projection.checked_depths _ (refinedSchedule.checked _ (refinedStageAt_mem i)))
  have hB : t.baseline.length ≤ 202 :=
    (SlotnetColumnFrame.framedStage_baseline_length (refinedStageAt i) frame).trans
      (Nat.add_le_add_right (refinedStage_limits i).1 _)
  have hK : t.switch.length ≤ 52 := by
    simpa only [t, SlotnetColumnFrame.framedStage, List.length_map] using (refinedStage_limits i).2
  have hword := stripMoves_length_le_of_cover hm rows cols t ht choice keys hp hs 202 52 hB hK pat
    (fun c hc => visitPatterns_complete i u _ _ choice c hc)
  have hpat : pat.length ≤ 2 ^ (BlockBudget.bits * u) +
      (heavies i u (allRows rows) (cols.map Fin.succ) choice).length := by
    unfold pat visitPatterns
    rw [List.length_map]
    have hrows : (allRows rows).Nodup := depthList_nodup _
    rw [OneTurnStage.sparsePatterns_length _ _ hrows, allRows_length]
    exact Nat.add_le_add_right (pattern_count_le i u h hlen) _
  have hp' := Nat.mul_le_mul_right (208 * h) hpat
  have he : (2 ^ (BlockBudget.bits * u) + (heavies i u (allRows rows) (cols.map Fin.succ) choice).length) *
      (208 * h) = 208 * (h * 2 ^ (BlockBudget.bits * u) +
        h * (heavies i u (allRows rows) (cols.map Fin.succ) choice).length) := by ring
  rw [he] at hp'
  change (blockMoves rows t keys).length ≤ _
  rw [blockMoves_length]
  change (stripMoves rows t keys).length ≤ cols.length + 404 * (h + 1) + pat.length * (208 * h) + 104 at hword
  exact hword.trans (by omega)

end Rubik.Cube.Slotnet61.Lookahead.SubstripRAM
