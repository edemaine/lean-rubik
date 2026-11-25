module

public import Rubik.OddHTMKernelCosetRecordedColumns

/-! Entries of different lengths can draw their columns from different subgroup radii. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

abbrev CosetColumnRows (n : Nat) := Fin n → Fin 40320 → Nat

def cosetColumnUnionAt {n : Nat} (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n) :
    List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest => source.pullFused routes (prior source.entry) ||| cosetColumnUnionAt routes prior rest

private theorem cosetColumnUnionAt_sound {n budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {radius : Fin n → Nat}
    {routes : Fin n → RawColumnRoute} {prior : CosetColumnRows n} {corner : Fin 40320}
    {sources : List (CosetColumnSource n)}
    (hits : ∀ j, (entries j).check base = true)
    (fit : ∀ j, (entries j).moves.length + radius j ≤ budget)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (solved : ∀ j c, RawColumnSound (radius j) c (prior j c))
    (checked : sources.all (fun source => source.check entries corner) = true) :
    RawCosetColumnSound (eval action (base.map turnAt)) budget corner (cosetColumnUnionAt routes prior sources) := by
  induction sources with
  | nil =>
    intro g _ marked
    simp [cosetColumnUnionAt] at marked
  | cons source rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    rw [cosetColumnUnionAt, source.pullFused_eq]
    exact (CosetColumnSource.sound (hits source.entry) (fit source.entry) (valid source.entry)
      (solved source.entry) head).or (ih tail)

def checkCosetColumnsAt {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun source => source.checkRecorded images corner) &&
    (sources.any (fun source => prior source.entry source.anchor == rawFullColumns) ||
      ((cosetColumnUnionAt routes prior sources ||| rawColumnHoleMask holes) == rawFullColumns))

theorem checkCosetColumnsAt_sound {n budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {radius : Fin n → Nat}
    {images : Fin n → Vector (Fin 8) 8} {routes : Fin n → RawColumnRoute} {prior : CosetColumnRows n}
    {corner : Fin 40320} {holes : List (Fin 40320)} {sources : List (CosetColumnSource n)}
    (hits : ∀ j, (entries j).check base = true)
    (fit : ∀ j, (entries j).moves.length + radius j ≤ budget)
    (imagesCorrect : ∀ (j : Fin n) (k : Fin 8), (images j)[k.val] = corners (routedPhaseWord (entries j).shift) k)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (solved : ∀ j c, RawColumnSound (radius j) c (prior j c))
    (repairs : CosetRowSound (eval action (base.map turnAt)) budget corner (rawColumnHoleBits corner holes))
    (checked : checkCosetColumnsAt images routes prior corner holes sources = true) :
    CosetRowSound (eval action (base.map turnAt)) budget corner physicalBits := by
  obtain ⟨geometry, covered⟩ := Bool.and_eq_true_iff.mp checked
  have sourcesChecked : sources.all (fun source => source.check entries corner) = true :=
    List.all_eq_true.mpr fun source used => source.check_of_recorded imagesCorrect
      (List.all_eq_true.mp geometry source used)
  rcases Bool.or_eq_true_iff.mp covered with full | combined
  · obtain ⟨source, used, entire⟩ := List.any_eq_true.mp full
    have sound := CosetColumnSource.sound (hits source.entry) (fit source.entry) (valid source.entry)
      (solved source.entry) (List.all_eq_true.mp sourcesChecked source used)
    intro g hc _
    apply sound g hc
    unfold CosetColumnSource.pull
    rw [(routes source.entry).apply_testBit (valid source.entry),
      (phaseRawOrbitRoute source.axis source.invert).apply_testBit (phaseRawOrbitRoute_valid _ _),
      beq_iff_eq.mp entire, rawFullColumns, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Fin.isLt _)
  · exact (cosetColumnUnionAt_sound hits fit valid solved sourcesChecked).with_holes repairs
      (beq_iff_eq.mp combined)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
