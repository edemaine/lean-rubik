module

public import Rubik.OddHTMKernelDepthFourSharedRows
public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMKernelRawCosetColumnCover
import Mathlib.Tactic

/-! A saved subgroup witness completes the same missing position for every
last turn of the ADM coset family. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

def depthFourADMUndoShift (entry : Fin 8) : List (Fin 18) :=
  (depthFourADMAEntry entry).shift.map fun t => recordedTurnCodes[t.val]

set_option maxRecDepth 8192 in
private theorem depthFourADMUndoShift_correct (i : Fin 8) :
    eval action ((depthFourADMUndoShift i).map turnAt) = (routedPhaseWord (depthFourADMAEntry i).shift).val⁻¹ := by
  rw [← routedPhaseCodes_eval, ← eval_undo action inverseTurn inverseTurn_action]
  congr 1
  fin_cases i <;> decide +kernel

private theorem depthFourADMAEntry_length (i : Fin 8) : (depthFourADMAEntry i).moves.length = 4 := by
  fin_cases i <;> rfl

structure ADMRepairWord where
  entry : Fin 8
  point : CosetSolutionWord

def ADMRepairWord.check (word : ADMRepairWord) : Bool :=
  word.point.check (depthFourADMUndoShift word.entry) 16

theorem ADMRepairWord.sound (last : Fin 18) {word : ADMRepairWord} (checked : word.check = true) :
    let q := pairedOfLegacy word.point.position
    CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 q.1 (2 ^ bitIndex q.2.1 q.2.2) := by
  dsimp only
  let a := routedPhaseWord (depthFourADMAEntry word.entry).shift
  intro g hc marked
  have reached := checkCosetSolutionWord_sound (depthFourADMUndoShift_correct word.entry) checked g hc marked
  have solved : SolvedBy 16 (a * g).val := by
    change SolvedBy 16 (a.val * g.val)
    simpa only [a, Subgroup.coe_inv, inv_inv] using reached.2
  have relative : CosetHit 1 16 (a * g).val :=
    ⟨(a * g).property.2, by simpa only [one_mul] using solvedBy_inverse solved⟩
  have translated := cosetHit_of_translated_ball (g := g⁻¹) (depthFourADM_entry_hit last word.entry)
    (by simpa only [inv_inv] using relative)
  rwa [depthFourADMAEntry_length] at translated

theorem ADMRepairWord.rows_sound (last : Fin 18) {words : List ADMRepairWord}
    (checked : words.all ADMRepairWord.check = true) (corner : Fin 40320) :
    CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 corner
      (rowBits corner (words.map fun word => pairedOfLegacy word.point.position)) := by
  induction words with
  | nil =>
    intro g _ marked
    simp [rowBits] at marked
  | cons w rest ih =>
    have ⟨first, tail⟩ := Bool.and_eq_true_iff.mp checked
    simp only [List.map_cons, rowBits]
    split
    · rename_i cornerEq
      have one := ADMRepairWord.sound last first
      dsimp only at one
      exact (cornerEq ▸ one).or (ih tail)
    · exact ih tail

structure ADMRepairColumn where
  corner : Fin 40320
  edge : Fin 40320
  witnesses : Vector (Fin 8 × Nat × Nat) 12

def ADMRepairColumn.word (col : ADMRepairColumn) (m : Fin 12) : ADMRepairWord :=
  let (entry, length, code) := col.witnesses[m.val]
  ⟨entry, ⟨(col.corner, col.edge, m), length, code⟩⟩

def ADMRepairColumn.check (col : ADMRepairColumn) : Bool :=
  (List.finRange 12).all fun m => (col.word m).check

def admRepairEdges (cols : List ADMRepairColumn) (corner : Fin 40320) : List (Fin 40320) :=
  (cols.filter fun col => col.corner == corner).map ADMRepairColumn.edge

theorem admRepairEdges_sound (last : Fin 18) {cols : List ADMRepairColumn}
    (checked : cols.all ADMRepairColumn.check = true) (corner : Fin 40320) :
    CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 corner
      (rawColumnHoleBits corner (admRepairEdges cols corner)) := by
  let words := cols.flatMap fun col => (List.finRange 12).map col.word
  have allWords : words.all ADMRepairWord.check = true := by
    apply List.all_eq_true.mpr
    intro word member
    obtain ⟨col, hc, membership⟩ := List.mem_flatMap.mp member
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp membership
    exact List.all_eq_true.mp (List.all_eq_true.mp checked col hc) m hm
  apply rawColumnHoleBits_sound_of_positions (positions := words.map fun word => word.point.position)
  · simpa only [List.map_map, Function.comp_def] using ADMRepairWord.rows_sound last allWords corner
  · intro edge he m
    obtain ⟨col, inFiltered, rfl⟩ := List.mem_map.mp he
    obtain ⟨member, hc⟩ := List.mem_filter.mp inFiltered
    exact List.mem_map.mpr ⟨col.word m,
      List.mem_flatMap.mpr ⟨col, member, List.mem_map_of_mem (List.mem_finRange m)⟩,
      Prod.ext (beq_iff_eq.mp hc) rfl⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
