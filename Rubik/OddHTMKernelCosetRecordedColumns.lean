module

public import Rubik.OddHTMKernelCosetFusedRoutes
public import Rubik.OddHTMKernelRecordedCosetRow

/-! Check corner routes using the saved images of each entry's adjustment. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def CosetColumnSource.checkRecorded {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (source : CosetColumnSource n) (corner : Fin 40320) : Bool :=
  checkRecordedCornerTranslation (images source.entry) corner source.mappedCorner &&
    checkRecordedOrbitCorner source.axis source.invert source.mappedCorner source.anchor

private theorem CosetColumnSource.check_of_recorded {n : Nat} {images : Fin n → Vector (Fin 8) 8}
    {entries : Fin n → CosetEntryWord} {source : CosetColumnSource n} {corner : Fin 40320}
    (correct : ∀ (j : Fin n) (k : Fin 8), (images j)[k.val] = corners (routedPhaseWord (entries j).shift) k)
    (checked : source.checkRecorded images corner = true) : source.check entries corner = true := by
  obtain ⟨shift, orbit⟩ := Bool.and_eq_true_iff.mp checked
  apply Bool.and_eq_true_iff.mpr
  exact ⟨beq_iff_eq.mpr (recordedCornerTranslation_eq (correct source.entry) shift),
    (checkRecordedOrbitCorner_eq _ _ _ _).symm ▸ orbit⟩

def checkCosetColumnsRecorded {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun source => source.checkRecorded images corner) &&
    cosetColumnsFusedCovered route prior holes sources

theorem checkCosetColumns_of_recorded {n : Nat} {images : Fin n → Vector (Fin 8) 8}
    {entries : Fin n → CosetEntryWord} {route : Fin n → RawColumnRoute} {prior : Fin 40320 → Nat}
    {corner : Fin 40320} {holes : List (Fin 40320)} {sources : List (CosetColumnSource n)}
    (correct : ∀ (j : Fin n) (k : Fin 8), (images j)[k.val] = corners (routedPhaseWord (entries j).shift) k)
    (checked : checkCosetColumnsRecorded images route prior corner holes sources = true) :
    checkCosetColumns entries route prior corner holes sources = true := by
  rw [← checkCosetColumnsFused_eq]
  obtain ⟨sourcesChecked, coverage⟩ := Bool.and_eq_true_iff.mp checked
  exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun source used =>
    source.check_of_recorded correct (List.all_eq_true.mp sourcesChecked source used), coverage⟩

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
