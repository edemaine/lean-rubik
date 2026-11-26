module

public import Rubik.OddHTMKernelCosetColumnRadii

/-! Reuse a column cover when the recorded entries have the same corner
images, edge routes, and subgroup inputs. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def CosetColumnSource.remap {n m : Nat} (source : CosetColumnSource n) (entry : Fin n → Fin m) :
    CosetColumnSource m :=
  ⟨entry source.entry, source.mappedCorner, source.axis, source.invert, source.anchor⟩

theorem checkCosetColumnsAt_remap_eq {n m : Nat}
    {oldImages : Fin n → Vector (Fin 8) 8} {newImages : Fin m → Vector (Fin 8) 8}
    {oldRoutes : Fin n → RawColumnRoute} {newRoutes : Fin m → RawColumnRoute}
    {oldPrior : CosetColumnRows n} {newPrior : CosetColumnRows m}
    (entry : Fin n → Fin m) (corner : Fin 40320) (holes : List (Fin 40320))
    (sources : List (CosetColumnSource n))
    (matched : ∀ s ∈ sources, newImages (entry s.entry) = oldImages s.entry ∧
      newRoutes (entry s.entry) = oldRoutes s.entry ∧ newPrior (entry s.entry) = oldPrior s.entry) :
    checkCosetColumnsAt newImages newRoutes newPrior corner holes (sources.map fun s => s.remap entry) =
      checkCosetColumnsAt oldImages oldRoutes oldPrior corner holes sources := by
  have same :
      ((sources.map fun s => s.remap entry).all (fun s => s.checkRecorded newImages corner) =
        sources.all (fun s => s.checkRecorded oldImages corner)) ∧
      ((sources.map fun s => s.remap entry).any (fun s => newPrior s.entry s.anchor == rawFullColumns) =
        sources.any (fun s => oldPrior s.entry s.anchor == rawFullColumns)) ∧
      (cosetColumnUnionAt newRoutes newPrior (sources.map fun s => s.remap entry) =
        cosetColumnUnionAt oldRoutes oldPrior sources) := by
    induction sources with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons source rest ih =>
      obtain ⟨images, route, prior⟩ := matched source List.mem_cons_self
      obtain ⟨geometry, full, cover⟩ := ih fun s hs => matched s (List.mem_cons_of_mem _ hs)
      have headGeometry :
          (source.remap entry).checkRecorded newImages corner = source.checkRecorded oldImages corner := by
        simp only [CosetColumnSource.checkRecorded, CosetColumnSource.remap, images]
      have headFull : (newPrior (source.remap entry).entry (source.remap entry).anchor == rawFullColumns) =
          (oldPrior source.entry source.anchor == rawFullColumns) := by
        simp only [CosetColumnSource.remap, prior]
      have headCover : (source.remap entry).pullFused newRoutes (newPrior (source.remap entry).entry) =
          source.pullFused oldRoutes (oldPrior source.entry) := by
        simp only [CosetColumnSource.pullFused, CosetColumnSource.remap, route, prior]
      simp only [List.map_cons, List.all_cons, List.any_cons, cosetColumnUnionAt, headGeometry,
        headFull, headCover, geometry, full, cover, and_self]
  simp only [checkCosetColumnsAt, same.1, same.2.1, same.2.2]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
