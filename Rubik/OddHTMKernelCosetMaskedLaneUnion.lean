module

public import Rubik.OddHTMKernelCosetFusedRoutes
public import Rubik.OddHTMRoutedPhaseRawFastRoute

/-! Combine verified subgroup rows only in the lanes assigned to each source. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

def CosetColumnSource.pullLaneFast {n : Nat} (source : CosetColumnSource n)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24) : Nat :=
  let moved := orbitMiddlePull source.axis source.invert (middle source.entry lane)
  let bits := (prior source.entry source.anchor).get moved
  (routes source.entry).applyFast ((phaseFusedOrbitRoute source.axis source.invert).applyFast bits)

theorem CosetColumnSource.pullLaneFast_eq {n : Nat} (source : CosetColumnSource n)
    (entries : Fin n → CosetEntryWord) (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes)
    (valid : (routes source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (middleEq : ∀ lane, middle source.entry lane = (step (routedPhaseWord (entries source.entry).shift)
      (0, 0, lane)).2.2) (lane : Fin 24) :
    source.pullLaneFast routes middle prior lane = source.pullLane entries routes prior lane := by
  simp only [CosetColumnSource.pullLaneFast, CosetColumnSource.pullLane, CosetColumnSource.lane,
    RawColumnRoute.applyFast_eq valid, RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _),
    phaseFusedOrbitRoute_apply, middleEq]

def maskedFastLaneUnion {n : Nat} (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24) : List (CosetColumnSource n × Nat) → Nat
  | [] => 0
  | (source, assigned) :: rest =>
    let tail := maskedFastLaneUnion routes middle prior lane rest
    if assigned.testBit lane.val then source.pullLaneFast routes middle prior lane ||| tail else tail

theorem maskedFastLaneUnion_eq {n : Nat} (entries : Fin n → CosetEntryWord)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (middleEq : ∀ j lane, middle j lane = (step (routedPhaseWord (entries j).shift) (0, 0, lane)).2.2)
    (sources : List (CosetColumnSource n × Nat)) :
    maskedFastLaneUnion routes middle prior lane sources =
      cosetLaneUnion entries routes prior lane ((sources.filter fun s => s.2.testBit lane.val).map Prod.fst) := by
  induction sources with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨source, mask⟩ := pair
    cases included : mask.testBit lane.val <;>
      simp only [maskedFastLaneUnion, included, Bool.false_eq_true, ite_false, ite_true, List.filter_cons,
        List.map_cons, cosetLaneUnion, source.pullLaneFast_eq entries routes middle prior
          (valid source.entry) (middleEq source.entry), ih]

theorem maskedFastLaneUnion_sound {n budget : Nat} {base : PositionPerm}
    {entries : Fin n → CosetEntryWord} {radius : Fin n → Nat} {middle : Fin n → Fin 24 → Fin 24}
    {routes : Fin n → RawColumnRoute} {prior : Fin n → Fin 40320 → RawLanes} {corner : Fin 40320}
    {sources : List (CosetColumnSource n × Nat)}
    (entriesHit : ∀ j, CosetHit base (entries j).moves.length (routedPhaseWord (entries j).shift).val)
    (fit : ∀ j, (entries j).moves.length + radius j ≤ budget)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (middleEq : ∀ j lane, middle j lane = (step (routedPhaseWord (entries j).shift) (0, 0, lane)).2.2)
    (rows : ∀ j c, RawLaneSound (radius j) c (prior j c))
    (geometry : ∀ p ∈ sources, p.1.check entries corner = true) :
    RawCosetLaneSound base budget corner (fun lane => maskedFastLaneUnion routes middle prior lane sources) := by
  intro g hc marked
  let lane := (PairedPhaseTwo.coords g).2.2
  let selected := (sources.filter fun source => source.2.testBit lane.val).map Prod.fst
  have checked : selected.all (fun source => source.check entries corner) = true := by
    apply List.all_eq_true.mpr
    intro source member
    obtain ⟨pair, needed, rfl⟩ := List.mem_map.mp member
    exact geometry pair (List.mem_of_mem_filter needed)
  have sound := cosetLaneUnion_sound entriesHit fit valid rows checked
  apply sound g hc
  change (cosetLaneUnion entries routes prior lane selected).testBit (rawEdgeRank g).val = true
  rw [← maskedFastLaneUnion_eq entries routes middle prior lane valid middleEq sources]
  exact marked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
