module

public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Replay saved corner images and disjoint swaps in the coset column cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def fastCosetColumnUnion {n : Nat} (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) :
    List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest =>
    let orbit := phaseFusedOrbitRoute source.axis source.invert
    (route source.entry).applyFast (orbit.applyFast (prior source.anchor)) |||
      fastCosetColumnUnion route prior rest

private theorem fastCosetColumnUnion_eq {n : Nat} {route : Fin n → RawColumnRoute}
    {pull : Fin n → Fin 40320 → Fin 40320} (valid : ∀ j, (route j).Valid (pull j))
    (prior : Fin 40320 → Nat) (sources : List (CosetColumnSource n)) :
    fastCosetColumnUnion route prior sources = cosetColumnFusedUnion route prior sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [fastCosetColumnUnion, cosetColumnFusedUnion, CosetColumnSource.pullFused, ih,
      RawColumnRoute.applyFast_eq (valid _), RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _)]

def checkFastCosetColumns {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun s => s.checkRecorded images corner) &&
    (sources.any (fun s => prior s.anchor == rawFullColumns) ||
      (fastCosetColumnUnion route prior sources ||| rawColumnHoleMask holes) == rawFullColumns)

theorem checkCosetColumns_of_fast {n : Nat} {images : Fin n → Vector (Fin 8) 8}
    {route : Fin n → RawColumnRoute} {entries : Fin n → CosetEntryWord}
    {pull : Fin n → Fin 40320 → Fin 40320} {prior : Fin 40320 → Nat} {corner : Fin 40320}
    {holes : List (Fin 40320)} {sources : List (CosetColumnSource n)}
    (valid : ∀ j, (route j).Valid (pull j))
    (correct : ∀ (j : Fin n) (k : Fin 8), (images j)[k.val] = corners (routedPhaseWord (entries j).shift) k)
    (checked : checkFastCosetColumns images route prior corner holes sources = true) :
    checkCosetColumns entries route prior corner holes sources = true := by
  apply checkCosetColumns_of_recorded correct
  simpa only [checkFastCosetColumns, checkCosetColumnsRecorded, cosetColumnsFusedCovered,
    fastCosetColumnUnion_eq valid] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
