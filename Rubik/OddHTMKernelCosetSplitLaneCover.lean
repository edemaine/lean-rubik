module

public import Rubik.OddHTMKernelCosetMaskedCover

/-! Check the column complement once and verify each saved lane separately. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo WordCertificate

def fastCosetLaneUnionAt {n : Nat} (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes) (m : Fin 24) : List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest => source.pullLaneFast routes middle prior m ||| fastCosetLaneUnionAt routes middle prior m rest

theorem fastCosetLaneUnionAt_eq {n : Nat} (entries : Fin n → CosetEntryWord)
    (routes : Fin n → RawColumnRoute) (middle : Fin n → Fin 24 → Fin 24)
    (prior : Fin n → Fin 40320 → RawLanes) (m : Fin 24)
    (valid : ∀ j, (routes j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (middleEq : ∀ j l, middle j l = (step (routedPhaseWord (entries j).shift) (0, 0, l)).2.2)
    (sources : List (CosetColumnSource n)) :
    fastCosetLaneUnionAt routes middle prior m sources = cosetLaneUnion entries routes prior m sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [fastCosetLaneUnionAt, cosetLaneUnion, ih,
      source.pullLaneFast_eq entries routes middle prior (valid source.entry) (middleEq source.entry)]

def checkCosetLaneAgainstHoles (corner : Fin 40320) (holes : Nat) (m : Fin 24) (solved : Nat) : Bool :=
  let needed := holes &&& allowedRawEdgeRanks corner m
  needed == 0 || (needed &&& solved) == needed

theorem RawCosetColumnSound.with_saved_lane_masks {base : PositionPerm} {budget columns holes : Nat}
    {corner : Fin 40320} {lanes : Fin 24 → Nat}
    (wide : RawCosetColumnSound base budget corner columns)
    (sparse : RawCosetLaneSound base budget corner lanes)
    (missing : rawFullColumns ^^^ columns = holes)
    (coverage : ∀ m, checkCosetLaneAgainstHoles corner holes m (lanes m) = true) :
    CosetRowSound base budget corner physicalBits := by
  apply wide.with_lane_masks sparse
  rw [missing]
  apply List.all_eq_true.mpr
  intro m _
  have present := coverage m
  simp only [checkCosetLaneAgainstHoles] at present
  rw [Vector.getElem_ofFn]
  rcases Bool.or_eq_true_iff.mp present with zero | checked
  · simp only [beq_iff_eq.mp zero, Nat.zero_and, beq_self_eq_true]
  · exact checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
