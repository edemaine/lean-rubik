module

public import Rubik.OddHTMKernelDepthFourADMARows
import Mathlib.Tactic

/-! A change to the last turn of the base word also changes the first turn
of each entry. The paired changes cancel, so all of the row checks can be shared. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

/-- The family of cosets sharing the eight subgroup entry effects. -/
def depthFourADMWord (last : Fin 18) : List (Fin 18) := [0, 3, 12, last]

private theorem inverseCode_action (t : Fin 18) :
    action (turnAt (inverseCode t)) = (action (turnAt t))⁻¹ := by
  have h : turnAt (inverseCode t) = inverseTurn (turnAt t) := by
    fin_cases t <;> decide +kernel
  rw [h, inverseTurn_action]

private theorem depthFourADM_cancel (last : Fin 18) (rest : List (Fin 18)) :
    eval action ((depthFourADMWord last ++ (inverseCode last :: rest)).map turnAt) =
      eval action ((([0, 3, 12] : List (Fin 18)) ++ rest).map turnAt) := by
  change eval action ((([0, 3, 12] : List (Fin 18)) ++ [last] ++ [inverseCode last] ++ rest).map turnAt) = _
  simp only [List.map_append, List.map_singleton, eval_append, eval_singleton, inverseCode_action]
  group

/-- The same subgroup element is reached in four turns after replacing the final turn. -/
theorem depthFourADM_entry_hit (last : Fin 18) (i : Fin 8) :
    CosetHit (eval action ((depthFourADMWord last).map turnAt)) (depthFourADMAEntry i).moves.length
      (routedPhaseWord (depthFourADMAEntry i).shift).val := by
  let rest := (depthFourADMAEntry i).moves.drop 1
  have starts : (depthFourADMAEntry i).moves = inverseCode 0 :: rest := by
    fin_cases i <;> rfl
  have packed : packedEffect (depthFourADMA ++ (depthFourADMAEntry i).moves) =
      packedEffect (routedPhaseCodes (depthFourADMAEntry i).shift) :=
    beq_iff_eq.mp (depthFourADMAEntry_checked i)
  have old : eval action ((depthFourADMA ++ (depthFourADMAEntry i).moves).map turnAt) =
      (routedPhaseWord (depthFourADMAEntry i).shift).val := by
    rw [← routedPhaseCodes_eval]
    apply Equiv.ext
    intro sticker
    obtain ⟨j, rfl⟩ := stickerAt_surjective sticker
    rw [← packedEffect_correct, ← packedEffect_correct, packed]
  have cancelled : eval action ((depthFourADMWord last ++ (inverseCode last :: rest)).map turnAt) =
      (routedPhaseWord (depthFourADMAEntry i).shift).val := by
    rw [depthFourADM_cancel]
    rw [starts] at old
    change eval action ((depthFourADMWord 0 ++ (inverseCode 0 :: rest)).map turnAt) = _ at old
    rwa [depthFourADM_cancel] at old
  apply cosetHit_iff.mpr
  refine ⟨(routedPhaseWord (depthFourADMAEntry i).shift).property.2,
    (inverseCode last :: rest).map turnAt, ?_, ?_⟩
  · rw [starts]
    simp only [List.length_map, List.length_cons]
    exact le_rfl
  · rwa [List.map_append, eval_append] at cancelled

/-- A subgroup row used in a partial cover can be translated into any member of the family. -/
theorem translatedRowSound_of_depthFourADM_entry (last : Fin 18) (i : Fin 8)
    {radius budget : Nat} {c : Fin 40320} {bits : Nat}
    (row : RowSound radius (routedCornerImage (depthFourADMAEntry i).shift c) bits)
    (fit : (depthFourADMAEntry i).moves.length + radius ≤ budget) :
    TranslatedRowSound (eval action ((depthFourADMWord last).map turnAt)) budget c
      (RowPull.ofMoves (depthFourADMAEntry i).shift, bits) :=
  ⟨routedPhaseWord (depthFourADMAEntry i).shift, (depthFourADMAEntry i).moves.length,
    radius, depthFourADM_entry_hit last i, RowPull.ofMoves_valid _, row, fit⟩

private theorem checkDepthFourADMRow_sound (last : Fin 18)
    (seeds : ∀ i, RowSound (depthFourADMASeed i).1 (depthFourADMASeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20
      (depthFourADMAPartialCorner i) physicalBits)
    {corner : Fin 40320} {code : Nat} (checked : checkDepthFourADMARow corner code = true) :
    CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 corner physicalBits := by
  cases h : code.testBit 0
  · let source := depthFourADMASource code
    have test : source.checkRecorded depthFourADMAEntry
        depthFourADMAEntryImages depthFourADMASeed 20 corner = true := by
      simpa only [checkDepthFourADMARow, h, Bool.false_eq_true, ite_false] using checked
    simp only [CosetRowSource.checkRecorded, Bool.and_eq_true] at test
    obtain ⟨⟨⟨translate, orbit⟩, path⟩, fit⟩ := test
    rw [checkRecordedOrbitCorner_eq] at orbit
    exact CosetRowSound.of_corner_path (depthFourADM_entry_hit last source.entry)
      (recordedCornerTranslation_eq (depthFourADMAEntryImages_correct _) translate)
      orbit (beq_iff_eq.mp path) (of_decide_eq_true fit) (seeds source.seed)
  · have same : corner = depthFourADMAPartialCorner (Fin.ofNat _ (code >>> 1)) := by
      simpa only [checkDepthFourADMARow, h, ite_true, beq_iff_eq] using checked
    rw [same]
    exact partialRows _

/-- The same checked corner blocks cover any final turn once their partial rows are solved. -/
theorem depthFourADM_solved_of_rows (last : Fin 18)
    (seeds : ∀ i, RowSound (depthFourADMASeed i).1 (depthFourADMASeed i).2 physicalBits)
    (partialRows : ∀ i, CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20
      (depthFourADMAPartialCorner i) physicalBits)
    (blocks : ∀ b, ∃ data, checkDepthFourADMABlock b data = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action ((depthFourADMWord last).map turnAt))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows (depthFourADMWord last) _ reachable phase
  intro corner
  let b : Fin 630 := ⟨corner.val / 64, by have := corner.isLt; omega⟩
  let j : Fin 64 := ⟨corner.val % 64, Nat.mod_lt _ (by decide)⟩
  have eq : depthFourADMACorner b j = corner := Fin.ext (Nat.div_add_mod corner.val 64)
  obtain ⟨data, checked⟩ := blocks b
  exact eq ▸ checkDepthFourADMRow_sound last seeds partialRows
    (List.all_eq_true.mp checked j (List.mem_finRange j))

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
