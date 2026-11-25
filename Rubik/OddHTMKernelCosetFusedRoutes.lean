module

public import Rubik.OddHTMKernelCosetRawLanes
public import Rubik.OddHTMRoutedPhaseFusedReplay

/-! Use one checked permutation network when transporting a subgroup row into a coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def CosetColumnSource.pullFused {n : Nat} (source : CosetColumnSource n) (route : Fin n → RawColumnRoute)
    (prior : Fin 40320 → Nat) : Nat :=
  (route source.entry).apply ((phaseFusedOrbitRoute source.axis source.invert).apply (prior source.anchor))

theorem CosetColumnSource.pullFused_eq {n : Nat} (source : CosetColumnSource n) (route : Fin n → RawColumnRoute)
    (prior : Fin 40320 → Nat) : source.pullFused route prior = source.pull route prior := by
  simp only [CosetColumnSource.pullFused, CosetColumnSource.pull, phaseFusedOrbitRoute_apply]

def cosetColumnFusedUnion {n : Nat} (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) :
    List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest => source.pullFused route prior ||| cosetColumnFusedUnion route prior rest

private theorem cosetColumnFusedUnion_eq {n : Nat} (route : Fin n → RawColumnRoute)
    (prior : Fin 40320 → Nat) (sources : List (CosetColumnSource n)) :
    cosetColumnFusedUnion route prior sources = cosetColumnUnion route prior sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih => simp only [cosetColumnFusedUnion, cosetColumnUnion, source.pullFused_eq, ih]

def cosetColumnsFusedCovered {n : Nat} (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.any (fun source => prior source.anchor == rawFullColumns) ||
    ((cosetColumnFusedUnion route prior sources ||| rawColumnHoleMask holes) == rawFullColumns)

def checkCosetColumnsFused {n : Nat} (entries : Fin n → CosetEntryWord)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) : Bool :=
  sources.all (fun source => source.check entries corner) && cosetColumnsFusedCovered route prior holes sources

theorem checkCosetColumnsFused_eq {n : Nat} (entries : Fin n → CosetEntryWord)
    (route : Fin n → RawColumnRoute) (prior : Fin 40320 → Nat) (corner : Fin 40320)
    (holes : List (Fin 40320)) (sources : List (CosetColumnSource n)) :
    checkCosetColumnsFused entries route prior corner holes sources =
      checkCosetColumns entries route prior corner holes sources := by
  simp only [checkCosetColumnsFused, checkCosetColumns, cosetColumnsFusedCovered, cosetColumnFusedUnion_eq]

def CosetColumnSource.pullLaneFused {n : Nat} (source : CosetColumnSource n)
    (move : Fin n → Fin 24 → Fin 24) (route : Fin n → RawColumnRoute)
    (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24) : Nat :=
  (route source.entry).apply ((phaseFusedOrbitRoute source.axis source.invert).apply
    ((prior source.entry source.anchor).get (orbitMiddlePull source.axis source.invert (move source.entry lane))))

theorem CosetColumnSource.pullLaneFused_eq {n : Nat} (source : CosetColumnSource n)
    {entries : Fin n → CosetEntryWord} {move : Fin n → Fin 24 → Fin 24}
    (valid : ∀ j m, move j m = (step (routedPhaseWord (entries j).shift) (0, 0, m)).2.2)
    (route : Fin n → RawColumnRoute) (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24) :
    source.pullLaneFused move route prior lane = source.pullLane entries route prior lane := by
  simp only [CosetColumnSource.pullLaneFused, CosetColumnSource.pullLane, CosetColumnSource.lane,
    phaseFusedOrbitRoute_apply, valid]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
