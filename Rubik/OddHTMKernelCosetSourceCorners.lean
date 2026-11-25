module

public import Rubik.OddHTMKernelCosetCornerCover
import Mathlib.Tactic

/-! Check each recorded source corner before reusing it across the lanes of a coset row. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

def checkCosetSourceCorners {n : Nat} (entries : Fin n → CosetEntryWord)
    (corner : Fin 40320) (origins : List (Fin n × Fin 40320)) : Bool :=
  origins.all fun (j, sourceCorner) => routedCornerImage (entries j).shift corner == sourceCorner

noncomputable def recordedCosetSources {n : Nat} (entries : Fin n → CosetEntryWord)
    (budget : Nat) (layers : Nat → Fin 40320 → SavedLanes)
    (origins : List (Fin n × Fin 40320)) : List (RowPull × SavedLanes) :=
  origins.map fun (j, sourceCorner) =>
    let entry := entries j
    (RowPull.ofMoves entry.shift, layers (budget - entry.moves.length) sourceCorner)

theorem recordedCosetSources_sound {n budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {corner : Fin 40320} {origins : List (Fin n × Fin 40320)}
    {layers : Nat → Fin 40320 → SavedLanes}
    (sound : ∀ r c, RowSound r c (packSavedLanes (layers r c)))
    (entryChecked : ∀ j, (entries j).check base = true)
    (entryFits : ∀ j, (entries j).moves.length ≤ budget)
    (originsChecked : checkCosetSourceCorners entries corner origins = true)
    (source : RowPull × SavedLanes) (used : source ∈ recordedCosetSources entries budget layers origins) :
    TranslatedRowSound (eval action (base.map turnAt)) budget corner (source.1, packSavedLanes source.2) := by
  obtain ⟨⟨j, c⟩, origin, rfl⟩ := List.mem_map.mp used
  have route : routedCornerImage (entries j).shift corner = c :=
    beq_iff_eq.mp (List.all_eq_true.mp originsChecked (j, c) origin)
  subst c
  exact translatedRowSound_of_entry (entryChecked j) (sound _ _) (by have := entryFits j; omega)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
