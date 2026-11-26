module

public import Rubik.OddHTMKernelCosetRawLanePoint

/-! Read one lane of a mixed row without expanding the other 23 lanes. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

def CosetColumnSource.laneMarkedMixedAt {n : Nat} (source : CosetColumnSource n)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawMixedRow) (q : DensePhaseTwo) : Bool :=
  let lane := middle source.entry (pairedOfLegacy q).2.2
  let image := orbitMiddlePull source.axis source.invert lane
  let edge := routeIndex (routes source.entry).stages q.2.1.val
  let address := routeIndex (phaseRawOrbitRoute source.axis source.invert).stages edge
  let row := prior source.entry source.anchor
  (row.2.get image).testBit address || row.1.testBit address

theorem CosetColumnSource.laneMarkedMixedAt_eq {n : Nat} (source : CosetColumnSource n)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawMixedRow) (q : DensePhaseTwo) :
    source.laneMarkedMixedAt routes middle prior q =
      source.laneMarkedAt routes middle (fun j c => mergeRawColumns (prior j c).1 (prior j c).2) q := by
  let lane := orbitMiddlePull source.axis source.invert (middle source.entry (pairedOfLegacy q).2.2)
  let address := routeIndex (phaseRawOrbitRoute source.axis source.invert).stages
    (routeIndex (routes source.entry).stages q.2.1.val)
  let row := prior source.entry source.anchor
  change (row.2[lane.val].testBit address || row.1.testBit address) =
    (mergeRawColumns row.1 row.2)[lane.val].testBit address
  simp only [mergeRawColumns, Vector.getElem_ofFn, Nat.testBit_or]
  exact Bool.or_comm _ _

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
