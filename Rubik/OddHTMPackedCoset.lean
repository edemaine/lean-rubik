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

structure PackedShiftCheck where
  layer : ByteArray
  shift : preservedPhase
  entryDepth : Nat
  radius : Nat

def PackedShiftCheck.sound (p : PositionPerm) (budget : Nat) (c : PackedShiftCheck) : Prop :=
  CosetHit p c.entryDepth c.shift.val ∧ RowSound 1 c.radius c.layer ∧
    c.entryDepth + c.radius ≤ budget

def checkPackedShifts (rows : Array MissingRow) (pull : preservedPhase → RowPull)
    (checks : List PackedShiftCheck) : Bool :=
  residualRowsCovered (checks.map fun c => (c.layer, pull c.shift)) rows

set_option maxHeartbeats 1000000 in
theorem checkPackedShifts_sound {layer : ByteArray} {primary : preservedPhase}
    {checks : List PackedShiftCheck} {p : PositionPerm}
    {depth radius : Nat} {pull : preservedPhase → RowPull}
    (hpull : ∀ a, pull a = rowPull a⁻¹)
    (hbase : CosetHit p depth (1 : preservedPhase).val)
    (hprimary : CosetHit p depth primary.val)
    (hball : RowSound 1 radius layer)
    (hvalid : ∀ c ∈ checks, c.sound p (depth + radius))
    (hcheck : checkPackedShifts
      (packedShiftResidual layer (missingRows layer) primary) pull checks = true)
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
  let probes := checks.map fun c => (c.layer, c.shift)
  have hprobes : residualRowsCovered (probes.map fun (bytes, a) => (bytes, rowPull a⁻¹))
      (subtractRows layer (rowPull primary⁻¹) (missingRows layer)) = true := by
    simpa only [checkPackedShifts, packedShiftResidual, fastRowPull_eq, hpull, probes,
      List.map_map, Function.comp_def] using hcheck
  obtain ⟨probe, hprobe, hmarked⟩ := residualRowsCovered_sound hprobes hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hprobe
  obtain ⟨hentry, hlayer, hbudget⟩ := hvalid c hc
  have h := cosetHit_of_translated_ball hentry (hlayer _ (hstep c.shift ▸ hmarked))
  exact ⟨h.1, solvedBy_mono h.2 hbudget⟩

def checkPackedRemaining (layer lower : ByteArray) (rows : Array MissingRow)
    (pull : preservedPhase → RowPull) (early late : List preservedPhase) : Bool :=
  let checks := early.map (fun a => (layer, pull a)) ++ late.map (fun a => (lower, pull a))
  residualRowsCovered checks rows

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
  let checks : List PackedShiftCheck := early.map (fun a => ⟨layer, a, depth, radius⟩) ++
    late.map (fun a => ⟨lower, a, lateDepth, lateRadius⟩)
  apply checkPackedShifts_sound (checks := checks) hpull hbase hprimary hball _ _ g
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨hearly a ha, hball, le_rfl⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact ⟨hlate a ha, hlower, hbudget⟩
  · simpa only [checkPackedRemaining, checkPackedShifts, checks, List.map_append, List.map_map, Function.comp_def]
      using hcheck

end Rubik.Cube.Odd.HTM
