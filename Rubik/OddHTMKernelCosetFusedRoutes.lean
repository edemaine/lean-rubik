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
