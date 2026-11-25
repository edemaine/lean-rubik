module

public import Rubik.OddHTMKernelCosetSymmetry
public import Rubik.OddHTMRoutedPhaseSavedLanes
import Mathlib.Tactic

/-! Check coset rows by reusing full subgroup rows and replaying partial rows where needed. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover WordCertificate

structure CosetEntryWord where
  moves : List (Fin 18)
  shift : List (Fin 10)

def CosetEntryWord.check (base : List (Fin 18)) (entry : CosetEntryWord) : Bool :=
  checkRoutedEntry base entry.moves entry.shift

theorem CosetEntryWord.hit {base : List (Fin 18)} {entry : CosetEntryWord}
    (checked : entry.check base = true) :
    CosetHit (eval action (base.map turnAt)) entry.moves.length (routedPhaseWord entry.shift).val :=
  checkRoutedEntry_sound checked

structure CosetRowSource (entries seeds : Nat) where
  entry : Fin entries
  corner : Fin 40320
  symmetry : Fin 16
  inverse : Bool
  representative : Fin 40320
  seed : Fin seeds
  path : List (Fin 10 × Bool)

def CosetRowSource.check {n m : Nat} (entries : Fin n → CosetEntryWord) (seeds : Fin m → Nat × Fin 40320)
    (budget : Nat) (corner : Fin 40320) (w : CosetRowSource n m) : Bool :=
  (routedCornerImage (entries w.entry).shift corner == w.corner) &&
    checkOrbitCorner w.symmetry w.inverse w.corner w.representative &&
    (pullCornerPath w.path w.representative == (seeds w.seed).2) &&
    decide ((entries w.entry).moves.length + ((seeds w.seed).1 + w.path.length) ≤ budget)

theorem CosetRowSource.sound {n m budget : Nat} {base : List (Fin 18)} {corner : Fin 40320}
    {entries : Fin n → CosetEntryWord} {seeds : Fin m → Nat × Fin 40320} {w : CosetRowSource n m}
    (entry : (entries w.entry).check base = true)
    (seed : RowSound (seeds w.seed).1 (seeds w.seed).2 physicalBits)
    (checked : w.check entries seeds budget corner = true) :
    CosetRowSound (eval action (base.map turnAt)) budget corner physicalBits := by
  simp only [CosetRowSource.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨shift, orbit⟩, path⟩, fit⟩ := checked
  exact CosetRowSound.of_corner_path (CosetEntryWord.hit entry) shift orbit path fit seed

theorem CosetRowSound.of_checked_sources {base : PositionPerm} {budget : Nat} {corner : Fin 40320}
    {sources : List (RowPull × Nat)} (valid : ∀ s ∈ sources, TranslatedRowSound base budget corner s)
    (complete : checkCosetRow 0 sources = true) : CosetRowSound base budget corner physicalBits := by
  have empty : CosetRowSound base budget corner 0 := by
    intro g hc hb
    simp at hb
  intro g hc _
  exact checkCosetRow_sound empty valid complete g hc

theorem translatedRowSound_of_entry {base : List (Fin 18)} {e : CosetEntryWord} {radius budget : Nat}
    {c : Fin 40320} {bits : Nat} (entry : e.check base = true)
    (row : RowSound radius (routedCornerImage e.shift c) bits) (fit : e.moves.length + radius ≤ budget) :
    TranslatedRowSound (eval action (base.map turnAt)) budget c (RowPull.ofMoves e.shift, bits) :=
  ⟨routedPhaseWord e.shift, e.moves.length, radius, e.hit entry, RowPull.ofMoves_valid e.shift, row, fit⟩

/-- The row checks cover any reachable position with the representative's phase-one signature. -/
theorem solvedBy_of_full_coset_rows (base : List (Fin 18)) {budget : Nat}
    (covers : ∀ c, CosetRowSound (eval action (base.map turnAt)) budget c physicalBits)
    {g : PositionPerm} (reachable : g ∈ cubeGroup) (phase : phaseOne g = phaseOne (eval action (base.map turnAt))) :
    SolvedBy budget g := by
  apply solvedBy_of_coset_rows (CosetBitmap.wordPosition (base.map turnAt)) _ reachable phase
  intro c q hc
  exact covers c q hc (physicalBits_marked _ _)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
