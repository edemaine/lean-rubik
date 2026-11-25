module

public import Rubik.OddHTMKernelCosetSolutionWords
public import Rubik.OddHTMKernelCosetSymmetry
public import Rubik.OddHTMKernelRawCosetColumnCover
public import Rubik.OddHTMTranslatedCosets

/-! A subgroup solution can repair the same column in each coset with the same entry shifts. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

def undoShift (shift : List (Fin 10)) : List (Fin 18) :=
  shift.map fun t => recordedTurnCodes[t.val]

private theorem undoShift_correct (shift : List (Fin 10)) :
    eval action ((undoShift shift).map turnAt) = (routedPhaseWord shift).val⁻¹ := by
  induction shift with
  | nil => rfl
  | cons t rest ih =>
    change eval action (recordedTurn t :: (undoShift rest).map turnAt) =
      ((recordedInverse t).val * (routedPhaseWord rest).val)⁻¹
    rw [eval_cons, ih, mul_inv_rev]
    rfl

structure ShiftedCosetRepairWord (n : Nat) where
  entry : Fin n
  point : CosetSolutionWord

def ShiftedCosetRepairWord.check {n : Nat} (shift : Fin n → List (Fin 10)) (radius : Nat)
    (word : ShiftedCosetRepairWord n) : Bool :=
  word.point.check (undoShift (shift word.entry)) radius

theorem ShiftedCosetRepairWord.sound {n radius depth : Nat} {base : PositionPerm}
    {shift : Fin n → List (Fin 10)} {word : ShiftedCosetRepairWord n}
    (hits : ∀ j, CosetHit base depth (routedPhaseWord (shift j)).val)
    (checked : word.check shift radius = true) :
    let q := pairedOfLegacy word.point.position
    CosetRowSound base (depth + radius) q.1 (2 ^ bitIndex q.2.1 q.2.2) := by
  dsimp only
  let a := routedPhaseWord (shift word.entry)
  intro g hc marked
  have reached := checkCosetSolutionWord_sound (undoShift_correct (shift word.entry)) checked g hc marked
  have solved : SolvedBy radius (a * g).val := by
    change SolvedBy radius (a.val * g.val)
    simpa only [a, Subgroup.coe_inv, inv_inv] using reached.2
  have relative : CosetHit 1 radius (a * g).val :=
    ⟨(a * g).property.2, by simpa only [one_mul] using solvedBy_inverse solved⟩
  exact cosetHit_of_translated_ball (g := g⁻¹) (hits word.entry)
    (by simpa only [inv_inv] using relative)

private theorem ShiftedCosetRepairWord.rows_sound {n depth radius : Nat} {base : PositionPerm}
    {shift : Fin n → List (Fin 10)} {words : List (ShiftedCosetRepairWord n)}
    (hits : ∀ j, CosetHit base depth (routedPhaseWord (shift j)).val)
    (checked : words.all (ShiftedCosetRepairWord.check shift radius) = true) (corner : Fin 40320) :
    CosetRowSound base (depth + radius) corner
      (rowBits corner (words.map fun word => pairedOfLegacy word.point.position)) := by
  induction words with
  | nil =>
    intro g _ marked
    simp [rowBits] at marked
  | cons w rest ih =>
    obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp checked
    simp only [List.map_cons, rowBits]
    split
    · rename_i atCorner
      have one := ShiftedCosetRepairWord.sound hits first
      dsimp only at one
      exact (atCorner ▸ one).or (ih tail)
    · exact ih tail

structure ShiftedCosetRepairColumn (n : Nat) where
  corner : Fin 40320
  edge : Fin 40320
  witnesses : Vector (Fin n × Nat × Nat) 12

def ShiftedCosetRepairColumn.word {n : Nat} (col : ShiftedCosetRepairColumn n) (m : Fin 12) :
    ShiftedCosetRepairWord n :=
  let (entry, length, code) := col.witnesses[m.val]
  ⟨entry, ⟨(col.corner, col.edge, m), length, code⟩⟩

def ShiftedCosetRepairColumn.check {n : Nat} (shift : Fin n → List (Fin 10)) (radius : Nat)
    (col : ShiftedCosetRepairColumn n) : Bool :=
  (List.finRange 12).all fun m => (col.word m).check shift radius

def shiftedRepairEdges {n : Nat} (cols : List (ShiftedCosetRepairColumn n))
    (corner : Fin 40320) : List (Fin 40320) :=
  (cols.filter fun col => col.corner == corner).map ShiftedCosetRepairColumn.edge

theorem shiftedRepairEdges_sound {n depth radius : Nat} {base : PositionPerm}
    {shift : Fin n → List (Fin 10)} {cols : List (ShiftedCosetRepairColumn n)}
    (hits : ∀ j, CosetHit base depth (routedPhaseWord (shift j)).val)
    (checked : cols.all (ShiftedCosetRepairColumn.check shift radius) = true) (corner : Fin 40320) :
    CosetRowSound base (depth + radius) corner (rawColumnHoleBits corner (shiftedRepairEdges cols corner)) := by
  let words := cols.flatMap fun col => (List.finRange 12).map col.word
  have allWords : words.all (ShiftedCosetRepairWord.check shift radius) = true := by
    apply List.all_eq_true.mpr
    intro word member
    obtain ⟨col, hc, membership⟩ := List.mem_flatMap.mp member
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp membership
    exact List.all_eq_true.mp (List.all_eq_true.mp checked col hc) m hm
  apply rawColumnHoleBits_sound_of_positions (positions := words.map fun word => word.point.position)
  · simpa only [List.map_map, Function.comp_def] using ShiftedCosetRepairWord.rows_sound hits allWords corner
  · intro edge he m
    obtain ⟨col, inFiltered, rfl⟩ := List.mem_map.mp he
    obtain ⟨member, hc⟩ := List.mem_filter.mp inFiltered
    exact List.mem_map.mpr ⟨col.word m,
      List.mem_flatMap.mpr ⟨col, member, List.mem_map_of_mem (List.mem_finRange m)⟩,
      Prod.ext (beq_iff_eq.mp hc) rfl⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
