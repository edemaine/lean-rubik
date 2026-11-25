module

public import Rubik.OddHTMKernelCosetCornerCover
public import Rubik.OddHTMKernelRawCosetColumnCover
public import Rubik.OddHTMRoutedPhaseRawOrbitReplay

/-! Combine subgroup columns from different admissible entries into a coset cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

structure CosetColumnSource (n : Nat) where
  entry : Fin n
  mappedCorner : Fin 40320
  axis : Fin 16
  invert : Bool
  anchor : Fin 40320

def CosetColumnSource.check {n : Nat} (entries : Fin n → CosetEntryWord)
    (source : CosetColumnSource n) (corner : Fin 40320) : Bool :=
  (routedCornerImage (entries source.entry).shift corner == source.mappedCorner) &&
    checkOrbitCorner source.axis source.invert source.mappedCorner source.anchor

def CosetColumnSource.pull {n : Nat} (source : CosetColumnSource n) (route : Fin n → RawColumnRoute)
    (prior : Fin 40320 → Nat) : Nat :=
  (route source.entry).apply ((phaseRawOrbitRoute source.axis source.invert).apply (prior source.anchor))

theorem CosetColumnSource.sound_of_hit {n radius budget : Nat} {entries : Fin n → CosetEntryWord}
    {base : PositionPerm} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {source : CosetColumnSource n} {corner : Fin 40320}
    (entry : CosetHit base (entries source.entry).moves.length (routedPhaseWord (entries source.entry).shift).val)
    (fit : (entries source.entry).moves.length + radius ≤ budget)
    (edge : (route source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (rows : ∀ c, RawColumnSound radius c (prior c))
    (checked : source.check entries corner = true) :
    RawCosetColumnSound base budget corner (source.pull route prior) := by
  obtain ⟨cornerCheck, orbitCheck⟩ := Bool.and_eq_true_iff.mp checked
  have anchor := checkOrbitCorner_sound orbitCheck
  have row : RawColumnSound radius (orbitCornerPull source.axis source.invert source.mappedCorner)
      (prior source.anchor) := by
    rw [anchor]
    exact rows source.anchor
  have translated := row.orbit (phaseRawOrbitRoute_valid source.axis source.invert)
  have mapped : (step (routedPhaseWord (entries source.entry).shift) (corner, 0, 0)).1 =
      source.mappedCorner := by
    rw [← routedCornerImage_correct]
    exact beq_iff_eq.mp cornerCheck
  have sourceRow : RawColumnSound radius
      (step (routedPhaseWord (entries source.entry).shift) (corner, 0, 0)).1
      ((phaseRawOrbitRoute source.axis source.invert).apply (prior source.anchor)) := by
    rw [mapped]
    exact translated
  have proved := RawColumnSound.translate entry edge sourceRow
  intro g hc marked
  have hit := proved g hc marked
  exact ⟨hit.1, solvedBy_mono hit.2 fit⟩

theorem CosetColumnSource.sound {n radius budget : Nat} {entries : Fin n → CosetEntryWord}
    {base : List (Fin 18)} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {source : CosetColumnSource n} {corner : Fin 40320}
    (entry : (entries source.entry).check base = true)
    (fit : (entries source.entry).moves.length + radius ≤ budget)
    (edge : (route source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (rows : ∀ c, RawColumnSound radius c (prior c))
    (checked : source.check entries corner = true) :
    RawCosetColumnSound (eval action (base.map turnAt)) budget corner (source.pull route prior) :=
  source.sound_of_hit (CosetEntryWord.hit entry) fit edge rows checked

def cosetColumnUnion {n : Nat} (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) :
    List (CosetColumnSource n) → Nat
  | [] => 0
  | s :: rest => s.pull route prior ||| cosetColumnUnion route prior rest

theorem cosetColumnUnion_sound_of_hits {n radius budget : Nat} {base : PositionPerm}
    {entries : Fin n → CosetEntryWord} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List (CosetColumnSource n)} {corner : Fin 40320}
    (entriesHit : ∀ j, CosetHit base (entries j).moves.length (routedPhaseWord (entries j).shift).val)
    (fit : ∀ j, (entries j).moves.length + radius ≤ budget)
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (rows : ∀ c, RawColumnSound radius c (prior c))
    (checked : sources.all (fun s => s.check entries corner) = true) :
    RawCosetColumnSound base budget corner (cosetColumnUnion route prior sources) := by
  induction sources with
  | nil =>
    intro g _ marked
    simp [cosetColumnUnion] at marked
  | cons source rest ih =>
    obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp checked
    exact (CosetColumnSource.sound_of_hit (entriesHit source.entry) (fit source.entry)
      (move source.entry) rows first).or (ih tail)

theorem cosetColumnUnion_sound {n radius budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List (CosetColumnSource n)} {corner : Fin 40320}
    (entriesChecked : ∀ j, (entries j).check base = true)
    (fit : ∀ j, (entries j).moves.length + radius ≤ budget)
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (rows : ∀ c, RawColumnSound radius c (prior c))
    (checked : sources.all (fun s => s.check entries corner) = true) :
    RawCosetColumnSound (eval action (base.map turnAt)) budget corner (cosetColumnUnion route prior sources) :=
  cosetColumnUnion_sound_of_hits (fun j => CosetEntryWord.hit (entriesChecked j)) fit move rows checked

def checkCosetColumns {n : Nat} (entries : Fin n → CosetEntryWord)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun s => s.check entries corner) &&
    (sources.any (fun source => prior source.anchor == rawFullColumns) ||
      ((cosetColumnUnion route prior sources ||| rawColumnHoleMask holes) == rawFullColumns))

theorem checkCosetColumns_sound_of_hits {n radius budget : Nat} {base : PositionPerm}
    {entries : Fin n → CosetEntryWord} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List (CosetColumnSource n)} {corner : Fin 40320} {holes : List (Fin 40320)}
    (entriesHit : ∀ j, CosetHit base (entries j).moves.length (routedPhaseWord (entries j).shift).val)
    (fit : ∀ j, (entries j).moves.length + radius ≤ budget)
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (rows : ∀ c, RawColumnSound radius c (prior c))
    (repaired : CosetRowSound base budget corner (rawColumnHoleBits corner holes))
    (checked : checkCosetColumns entries route prior corner holes sources = true) :
    CosetRowSound base budget corner physicalBits := by
  obtain ⟨sources, cover⟩ := Bool.and_eq_true_iff.mp checked
  rcases Bool.or_eq_true_iff.mp cover with full | combined
  · obtain ⟨s, used, allColumns⟩ := List.any_eq_true.mp full
    have ready := CosetColumnSource.sound_of_hit (entriesHit s.entry) (fit s.entry) (move s.entry)
      rows (List.all_eq_true.mp sources s used)
    intro g hc _
    apply ready g hc
    unfold CosetColumnSource.pull
    rw [(route s.entry).apply_testBit (move s.entry),
      (phaseRawOrbitRoute s.axis s.invert).apply_testBit (phaseRawOrbitRoute_valid s.axis s.invert),
      beq_iff_eq.mp allColumns, rawFullColumns, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Fin.isLt _)
  · exact (cosetColumnUnion_sound_of_hits entriesHit fit move rows sources).with_holes repaired
      (beq_iff_eq.mp combined)

theorem checkCosetColumns_sound {n radius budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List (CosetColumnSource n)} {corner : Fin 40320} {holes : List (Fin 40320)}
    (entriesChecked : ∀ j, (entries j).check base = true)
    (fit : ∀ j, (entries j).moves.length + radius ≤ budget)
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (rows : ∀ c, RawColumnSound radius c (prior c))
    (repaired : CosetRowSound (eval action (base.map turnAt)) budget corner (rawColumnHoleBits corner holes))
    (checked : checkCosetColumns entries route prior corner holes sources = true) :
    CosetRowSound (eval action (base.map turnAt)) budget corner physicalBits :=
  checkCosetColumns_sound_of_hits (fun j => CosetEntryWord.hit (entriesChecked j)) fit move rows repaired checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
