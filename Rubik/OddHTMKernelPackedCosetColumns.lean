module

public import Rubik.OddHTMKernelPackedCornerRankData
public import Rubik.OddHTMKernelCosetColumnRadii

/-! Use the checked corner table for both uniform and varying entry radii. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def checkCosetColumnsAtPacked {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun source => source.checkPacked recordedCornerRankTable images corner) &&
    (sources.any (fun source => prior source.entry source.anchor == rawFullColumns) ||
      ((cosetColumnUnionAt routes prior sources ||| rawColumnHoleMask holes) == rawFullColumns))

theorem checkCosetColumnsAtPacked_eq {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) :
    checkCosetColumnsAtPacked images routes prior corner holes sources =
      checkCosetColumnsAt images routes prior corner holes sources := by
  simp only [checkCosetColumnsAtPacked, checkCosetColumnsAt,
    CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked]

def checkCosetColumnsPacked {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  checkCosetColumnsAtPacked images route (fun _ => prior) corner holes sources

theorem checkCosetColumnsPacked_eq {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) :
    checkCosetColumnsPacked images route prior corner holes sources =
      checkCosetColumnsRecorded images route prior corner holes sources := by
  have union (selected : List (CosetColumnSource n)) :
      cosetColumnUnionAt route (fun _ => prior) selected = cosetColumnFusedUnion route prior selected := by
    induction selected with
    | nil => rfl
    | cons source rest ih => simp only [cosetColumnUnionAt, cosetColumnFusedUnion, ih]
  simp only [checkCosetColumnsPacked, checkCosetColumnsAtPacked_eq, checkCosetColumnsAt,
    checkCosetColumnsRecorded, cosetColumnsFusedCovered, union]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
