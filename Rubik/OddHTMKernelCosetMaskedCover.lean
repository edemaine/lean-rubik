module

public import Rubik.OddHTMKernelCosetLaneMasks
public import Rubik.OddHTMKernelCosetMaskedLaneUnion
public import Rubik.OddHTMKernelPackedCosetColumns

/-! Verify full columns first, then combine lane masks and saved word repairs. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

def fastCosetColumnUnionAt {n : Nat} (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n) :
    List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest =>
    (routes source.entry).applyFast
      ((phaseFusedOrbitRoute source.axis source.invert).applyFast (prior source.entry source.anchor)) |||
        fastCosetColumnUnionAt routes prior rest

theorem fastCosetColumnUnionAt_eq {n : Nat} (entries : Fin n → CosetEntryWord)
    (routes : Fin n → RawColumnRoute) (prior : CosetColumnRows n)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (sources : List (CosetColumnSource n)) :
    fastCosetColumnUnionAt routes prior sources = cosetColumnUnionAt routes prior sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [fastCosetColumnUnionAt, cosetColumnUnionAt, CosetColumnSource.pullFused, ih,
      RawColumnRoute.applyFast_eq (valid _), RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _)]

def checkCosetMaskedCover {n : Nat} (images : Fin n → Vector (Fin 8) 8)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawMixedRow) (corner : Fin 40320) (repairs : Fin 24 → Nat)
    (sources : List (CosetColumnSource n × Nat)) (columnCount : Nat) : Bool :=
  let columns := fastCosetColumnUnionAt routes (fun j c => (prior j c).1)
    ((sources.take columnCount).map Prod.fst)
  sources.all (fun s => s.1.checkPacked recordedCornerRankTable images corner) &&
    (columns == rawFullColumns ||
      checkRawColumnsInLanes corner (rawFullColumns ^^^ columns) (Vector.ofFn fun lane =>
        maskedFastLaneUnion routes middle (fun j c => (prior j c).2) lane sources ||| repairs lane))

set_option maxHeartbeats 1000000 in
theorem checkCosetMaskedCover_sound {n budget : Nat} {base : List (Fin 18)}
    {entries : Fin n → CosetEntryWord} {radius : Fin n → Nat} {images : Fin n → Vector (Fin 8) 8}
    {routes : Fin n → RawColumnRoute} {middle : Fin n → Fin 24 → Fin 24}
    {prior : Fin n → Fin 40320 → RawMixedRow} {corner : Fin 40320} {repairs : Fin 24 → Nat}
    {sources : List (CosetColumnSource n × Nat)} {columnCount : Nat}
    (hits : ∀ j, (entries j).check base = true)
    (fit : ∀ j, (entries j).moves.length + radius j ≤ budget)
    (imagesCorrect : ∀ (j : Fin n) (k : Fin 8), (images j)[k.val] =
      corners (routedPhaseWord (entries j).shift) k)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (middleEq : ∀ j lane, middle j lane = (step (routedPhaseWord (entries j).shift) (0, 0, lane)).2.2)
    (rows : ∀ j c, (prior j c).Sound (radius j) c)
    (repairsSound : RawCosetLaneSound (eval action (base.map turnAt)) budget corner repairs)
    (checked : checkCosetMaskedCover images routes middle prior corner repairs sources columnCount = true) :
    CosetRowSound (eval action (base.map turnAt)) budget corner physicalBits := by
  obtain ⟨geometry, coverage⟩ := Bool.and_eq_true_iff.mp checked
  have checkedSource (s : CosetColumnSource n × Nat) (member : s ∈ sources) :
      s.1.check entries corner = true := by
    apply s.1.check_of_recorded imagesCorrect
    simpa only [CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked] using
      List.all_eq_true.mp geometry s member
  have checkedColumns : ((sources.take columnCount).map Prod.fst).all
      (fun source => source.check entries corner) = true := by
    apply List.all_eq_true.mpr
    intro source member
    obtain ⟨pair, takeMember, rfl⟩ := List.mem_map.mp member
    exact checkedSource pair (List.mem_of_mem_take takeMember)
  have wide := cosetColumnUnionAt_sound hits fit valid (fun j c => (rows j c).1) checkedColumns
  rw [← fastCosetColumnUnionAt_eq entries routes _ valid] at wide
  rcases Bool.or_eq_true_iff.mp coverage with full | sparse
  · intro g hc _
    apply wide g hc
    rw [beq_iff_eq.mp full, rawFullColumns, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (rawEdgeRank g).isLt
  · have someLanes : RawCosetLaneSound (eval action (base.map turnAt)) budget corner
        (fun lane => maskedFastLaneUnion routes middle (fun j c => (prior j c).2) lane sources) :=
      maskedFastLaneUnion_sound (fun j => (entries j).hit (hits j)) fit valid middleEq
        (fun j c => (rows j c).2) checkedSource
    exact wide.with_lane_masks (someLanes.or repairsSound) sparse

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
