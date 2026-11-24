module

public import Rubik.OddHTMRowMissing
public import Rubik.OddHTMFastRowPull
public import Rubik.OddHTMTranslatedCosets
import Mathlib.Tactic

/-! Check a coset with several entries against shared phase-two layers.
The residual of the first alternate entry can be reused across cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

def packedShiftResidual (layer : ByteArray) (rows : Array MissingRow) (shift : preservedPhase) :
    Array MissingRow :=
  subtractRows layer (fastRowPull shift⁻¹) rows

def checkPackedRemaining (layer lower : ByteArray) (rows : Array MissingRow)
    (pull : preservedPhase → RowPull) (early late : List preservedPhase) : Bool :=
  let checks := early.map (fun a => (layer, pull a)) ++ late.map (fun a => (lower, pull a))
  residualRowsCovered checks rows

set_option maxHeartbeats 1000000 in
theorem checkPackedRemaining_sound {layer lower : ByteArray} {primary : preservedPhase}
    {early late : List preservedPhase} {p : PositionPerm}
    {depth radius lateDepth lateRadius : Nat} {pull : preservedPhase → RowPull}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hbase : CosetHit p depth (1 : preservedPhase).val)
    (hprimary : CosetHit p depth primary.val)
    (hearly : ∀ a ∈ early, CosetHit p depth a.val)
    (hlate : ∀ a ∈ late, CosetHit p lateDepth a.val)
    (hball : RowSound 1 radius layer) (hlower : RowSound 1 lateRadius lower)
    (hbudget : lateDepth + lateRadius ≤ depth + radius)
    (hcheck : checkPackedRemaining layer lower
      (packedShiftResidual layer (missingRows layer) primary) pull early late = true)
    (g : preservedPhase) : CosetHit p (depth + radius) g.val := by
  let q := rowCoords g⁻¹
  by_cases h0 : rowMarked layer q = true
  · exact cosetHit_of_translated_ball hbase (hball _ (by simpa only [one_mul, q] using h0))
  have hstep (a : preservedPhase) : denseStep a q = rowCoords (a * g⁻¹) := denseStep_correct _ _
  by_cases h1 : rowMarked layer (denseStep primary q) = true
  · exact cosetHit_of_translated_ball hprimary (hball _ (hstep primary ▸ h1))
  have hmiss0 : rowMarked layer q = false := by
    cases h : rowMarked layer q <;> simp_all
  have hmiss1 : rowMarked layer (denseStep primary q) = false := by
    cases h : rowMarked layer (denseStep primary q) <;> simp_all
  have hm : PackedRowMember q (subtractRows layer (rowPull primary⁻¹) (missingRows layer)) :=
    packedRowMember_subtractRows.mpr ⟨(packedRowMember_missingRows _ _).mpr hmiss0, hmiss1⟩
  let checks := early.map (fun a => (layer, a)) ++ late.map (fun a => (lower, a))
  have hchecks : residualRowsCovered (checks.map fun (bytes, a) => (bytes, rowPull a⁻¹))
      (subtractRows layer (rowPull primary⁻¹) (missingRows layer)) = true := by
    simpa only [checkPackedRemaining, packedShiftResidual, fastRowPull_eq, hpull, checks, List.map_append,
      List.map_map, Function.comp_def] using hcheck
  obtain ⟨⟨bytes, a⟩, ha, hmarked⟩ := residualRowsCovered_sound hchecks hm
  rcases List.mem_append.mp ha with he | hl
  · obtain ⟨b, hb, hp⟩ := List.mem_map.mp he
    rw [← hp] at hmarked
    exact cosetHit_of_translated_ball (hearly b hb) (hball _ (hstep b ▸ hmarked))
  · obtain ⟨b, hb, hp⟩ := List.mem_map.mp hl
    rw [← hp] at hmarked
    have h := cosetHit_of_translated_ball (hlate b hb) (hlower _ (hstep b ▸ hmarked))
    exact ⟨h.1, solvedBy_mono h.2 hbudget⟩

end Rubik.Cube.Odd.HTM
