module

public import Rubik.OddHTMKernelAPrefixMask
public import Rubik.OddHTMKernelCosetColumnLaneRows
import Mathlib.Tactic

/-! The two one-turn entries supply the common cover used by the A extensions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

private theorem shortEntryImages (i : Fin 2) (j : Fin 8) :
    (agPrefixEntryImages i)[j.val] = corners (routedPhaseWord (aPrefixDirectEntry i).shift) j := by
  have same : (aPrefixDirectEntry i).shift = (agPrefixDirectEntry i).shift := by
    fin_cases i <;> decide +kernel
  rw [same]
  exact agPrefixEntryImages_correct i j

private theorem shortEntry_checked (i : Fin 2) : (aPrefixDirectEntry i).check aPrefix = true := by
  fin_cases i <;> decide +kernel

private theorem shortEntry_fit (i : Fin 2) : (aPrefixDirectEntry i).moves.length + 16 ≤ 17 := by
  fin_cases i <;> decide

private theorem shortEntryShiftOne : routedPhaseWord (aPrefixDirectEntry 1).shift = recordedInverse 0 := by
  change recordedInverse 0 * 1 = recordedInverse 0
  exact mul_one _

def aPrefixShortColumnShift (i : Fin 2) : RawColumnRoute :=
  if i = 0 then ⟨[]⟩ else phaseRawMoveRoute 0

theorem aPrefixShortColumnShift_valid (i : Fin 2) :
    (aPrefixShortColumnShift i).Valid (rawEdgeMul (routedPhaseWord (aPrefixDirectEntry i).shift)) := by
  fin_cases i
  · refine ⟨fun _ mem => (List.not_mem_nil mem).elim, fun _ mem => (List.not_mem_nil mem).elim, ?_⟩
    intro e
    change e.val = (rawEdgeMul 1 e).val
    rw [rawEdgeMul_one]
    rfl
  · change (phaseRawMoveRoute 0).Valid (rawEdgeMul (routedPhaseWord (aPrefixDirectEntry 1).shift))
    rw [shortEntryShiftOne]
    exact phaseRawMoveRoute_valid 0

def aPrefixShortMiddlePull (i : Fin 2) (m : Fin 24) : Fin 24 :=
  if i = 0 then m else recordedMoves[0].pull.middle m

theorem aPrefixShortMiddlePull_valid (i : Fin 2) (m : Fin 24) :
    aPrefixShortMiddlePull i m = (step (routedPhaseWord (aPrefixDirectEntry i).shift) (0, 0, m)).2.2 := by
  fin_cases i
  · change m = (permIndex 4) (middle (1 : preservedPhase) * (permIndex 4).symm m)
    rw [map_one, one_mul]
    exact ((permIndex 4).apply_symm_apply m).symm
  · change recordedMoves[0].pull.middle m = (step (routedPhaseWord (aPrefixDirectEntry 1).shift) (0, 0, m)).2.2
    rw [shortEntryShiftOne]
    exact (recordedPulls_valid 0).middle (0, 0, m)

def aPrefixShortRepairs (extra : Fin 40320 → Fin 24 → Nat) (c : Fin 40320) (m : Fin 24) : Nat :=
  cosetRepairLaneFast ((aPrefixPointWordsFor c).map CosetSolutionWord.position) c m ||| extra c m

private theorem aPrefixShortRepairs_sound {extra : Fin 40320 → Fin 24 → Nat}
    (proved : ∀ c, RawCosetLaneSound (eval action (aPrefix.map turnAt)) 17 c (extra c)) (c : Fin 40320) :
    RawCosetLaneSound (eval action (aPrefix.map turnAt)) 17 c (aPrefixShortRepairs extra c) := by
  have recorded := cosetRepairLane_sound (points := (aPrefixPointWordsFor c).map CosetSolutionWord.position)
    (by simpa only [CosetSolutionWord.rows, List.map_map, Function.comp_def] using aPrefixPointRowsFor_sound c)
  intro g hc marked
  simp only [aPrefixShortRepairs, cosetRepairLaneFast_eq, Nat.testBit_or, Bool.or_eq_true] at marked
  exact marked.elim (recorded g hc) (proved c g hc)

abbrev APrefixShortBlock := Vector (CosetColumnLaneSources 2) 64

def checkAPrefixShortBlock (columns : Fin 40320 → Nat) (lanes : Fin 40320 → RawLanes)
    (extra : Fin 40320 → Fin 24 → Nat) (b : Fin 630) (block : APrefixShortBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := agPrefixCorner b j
    block[j.val].check agPrefixEntryImages aPrefixShortMiddlePull aPrefixShortColumnShift
      (fun _ => columns) (fun _ => lanes) c (aPrefixShortRepairs extra c) aPrefixHolePositions

theorem aPrefix_masked_rows_of_short_blocks {columns : Fin 40320 → Nat} {lanes : Fin 40320 → RawLanes}
    {extra : Fin 40320 → Fin 24 → Nat}
    (columnSound : ∀ c, RawColumnSound 16 c (columns c)) (laneSound : ∀ c, RawLaneSound 16 c (lanes c))
    (repairsSound : ∀ c, RawCosetLaneSound (eval action (aPrefix.map turnAt)) 17 c (extra c))
    (blocks : Fin 630 → APrefixShortBlock)
    (checked : ∀ b, checkAPrefixShortBlock columns lanes extra b (blocks b) = true) (c : Fin 40320) :
    CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (physicalBits ^^^ aPrefixHoles c) := by
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : agPrefixCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact CosetColumnLaneSources.sound shortEntry_checked shortEntry_fit shortEntryImages aPrefixShortMiddlePull_valid
    aPrefixShortColumnShift_valid (fun _ => columnSound) (fun _ => laneSound) (aPrefixShortRepairs_sound repairsSound _)
    (List.all_eq_true.mp (checked b) j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
