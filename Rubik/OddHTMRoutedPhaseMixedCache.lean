module

public import Rubik.OddHTMRoutedPhaseRawMixed

/-! Save the normalized values of subgroup rows used repeatedly during replay. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

structure RawMixedCacheEntry where
  corner : Fin 40320
  value : RawMixedRow

def RawMixedCacheEntry.check (prior : Fin 40320 → RawMixedRow) (entry : RawMixedCacheEntry) : Bool :=
  decide (entry.value = prior entry.corner)

def cachedRawMixedRows (prior : Fin 40320 → RawMixedRow) (saved : List RawMixedCacheEntry)
    (c : Fin 40320) : RawMixedRow :=
  ((saved.find? fun entry => entry.corner == c).map RawMixedCacheEntry.value).getD (prior c)

theorem cachedRawMixedRows_eq {prior : Fin 40320 → RawMixedRow} {saved : List RawMixedCacheEntry}
    (checked : saved.all (RawMixedCacheEntry.check prior) = true) (c : Fin 40320) :
    cachedRawMixedRows prior saved c = prior c := by
  unfold cachedRawMixedRows
  cases found : saved.find? (fun entry => entry.corner == c) with
  | none => rfl
  | some entry =>
    have member := List.mem_of_find?_eq_some found
    have same := beq_iff_eq.mp (List.find?_some
      (p := fun entry : RawMixedCacheEntry => entry.corner == c) found)
    change entry.value = prior c
    exact (of_decide_eq_true (List.all_eq_true.mp checked entry member)).trans (congrArg prior same)

theorem cachedRawMixedRows_sound {radius : Nat} {prior : Fin 40320 → RawMixedRow}
    {saved : List RawMixedCacheEntry} (sound : ∀ c, (prior c).Sound radius c)
    (checked : saved.all (RawMixedCacheEntry.check prior) = true) (c : Fin 40320) :
    (cachedRawMixedRows prior saved c).Sound radius c := by
  rw [cachedRawMixedRows_eq checked]
  exact sound c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
