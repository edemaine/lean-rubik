module

public import Rubik.OddHTMKernelCosetMaskedCover

/-! Check column-only covers using packed geometry and the single-row swap network. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

def checkCosetColumnsAtFast {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun source => source.checkPacked recordedCornerRankTable images corner) &&
    (sources.any (fun source => prior source.entry source.anchor == rawFullColumns) ||
      ((fastCosetColumnUnionAt routes prior sources ||| rawColumnHoleMask holes) == rawFullColumns))

theorem checkCosetColumnsAtFast_eq {n : Nat} (entries : Fin n → CosetEntryWord)
    (images : Fin n → Vector (Fin 8) 8) (routes : Fin n → RawColumnRoute)
    (prior : CosetColumnRows n)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (corner : Fin 40320) (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) :
    checkCosetColumnsAtFast images routes prior corner holes sources =
      checkCosetColumnsAt images routes prior corner holes sources := by
  simp only [checkCosetColumnsAtFast, checkCosetColumnsAt, fastCosetColumnUnionAt_eq entries _ _ valid,
    CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
