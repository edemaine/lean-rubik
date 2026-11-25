module

public import Rubik.OddHTMPairedPhaseTwo
public import Rubik.PackedBitRows
import Mathlib.Tactic

/-! Replay saved phase-two rows one corner permutation at a time. Within a row,
each middle-edge lane holds a bitmap of the 20,160 paired edge ranks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

def bitIndex (edge : Fin 20160) (middle : Fin 24) : Nat :=
  20160 * middle.val + edge.val

/-- Each set bit is reachable in the given budget. -/
def RowSound (radius : Nat) (corner : Fin 40320) (bits : Nat) : Prop :=
  ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = corner →
    bits.testBit (bitIndex (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2) = true →
    CosetHit 1 radius g.val

structure RowPull where
  corner : Fin 40320 → Fin 40320
  edge : List BitRouteStage
  middle : Fin 24 → Fin 24

/-- The recorded pull computes left multiplication by the given permutation. -/
structure RowPull.Valid (pull : RowPull) (a : preservedPhase) : Prop where
  stages : ∀ s ∈ pull.edge, s.valid = true
  bounds : ∀ s ∈ pull.edge, s.lower <<< s.distance < 2 ^ 20160
  corner : ∀ q : Coordinates, pull.corner q.1 = (step a q).1
  edge : ∀ q : Coordinates, routeIndex pull.edge q.2.1.val = (step a q).2.1.val
  middle : ∀ q : Coordinates, pull.middle q.2.2 = (step a q).2.2

def laneAt (bits : Nat) (middle : Fin 24) : Nat :=
  (bits >>> (20160 * middle.val)) % 2 ^ 20160

def RowPull.apply (pull : RowPull) (bits : Nat) : Nat :=
  let routed := applyRowsRoute 20160 24 pull.edge bits
  packRows 20160 ((List.finRange 24).map fun m => laneAt routed (pull.middle m))

private theorem laneAt_testBit (bits : Nat) (edge : Fin 20160) (middle : Fin 24) :
    (laneAt bits middle).testBit edge.val = bits.testBit (bitIndex edge middle) := by
  simp only [laneAt, bitIndex, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    decide_eq_true edge.isLt, Bool.true_and]

theorem RowPull.apply_testBit {pull : RowPull} {a : preservedPhase} (h : pull.Valid a)
    (bits : Nat) (q : Coordinates) :
    (pull.apply bits).testBit (bitIndex q.2.1 q.2.2) =
      bits.testBit (bitIndex (step a q).2.1 (step a q).2.2) := by
  unfold RowPull.apply bitIndex
  rw [packRows_testBit _ _ _ _ q.2.1.isLt]
  have hi : q.2.2.val <
      ((List.finRange 24).map fun m =>
        laneAt (applyRowsRoute 20160 24 pull.edge bits) (pull.middle m)).length := by simp
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_map, List.getElem_finRange]
  change (laneAt (applyRowsRoute 20160 24 pull.edge bits) (pull.middle q.2.2)).testBit
    q.2.1.val = _
  rw [laneAt_testBit, bitIndex, applyRowsRoute_testBit 20160 24 _ h.stages h.bounds
    _ _ _ (pull.middle q.2.2).isLt q.2.1.isLt, h.edge, h.middle]

theorem RowSound.mono {r s : Nat} {c : Fin 40320} {bits : Nat}
    (h : RowSound r c bits) (hrs : r ≤ s) : RowSound s c bits := by
  intro g hc hb
  obtain ⟨hp, hw⟩ := h g hc hb
  exact ⟨hp, solvedBy_mono hw hrs⟩

theorem RowSound.or {r : Nat} {c : Fin 40320} {a b : Nat}
    (ha : RowSound r c a) (hb : RowSound r c b) : RowSound r c (a ||| b) := by
  intro g hc hm
  rw [Nat.testBit_or] at hm
  rcases Bool.or_eq_true_iff.mp hm with h | h
  · exact ha g hc h
  · exact hb g hc h

theorem RowSound.zero (r : Nat) (c : Fin 40320) : RowSound r c 0 := by
  intro g hc hb
  simp at hb

theorem RowSound.singleton : RowSound 0 (PairedPhaseTwo.coords 1).1
    (2 ^ bitIndex (PairedPhaseTwo.coords 1).2.1 (PairedPhaseTwo.coords 1).2.2) := by
  intro g hc hb
  rw [Nat.testBit_two_pow] at hb
  have he := of_decide_eq_true hb
  have hE := (PairedPhaseTwo.coords (1 : preservedPhase)).2.1.isLt
  have hgE := (PairedPhaseTwo.coords g).2.1.isLt
  unfold bitIndex at he
  have hg : g = 1 := coords_injective
    (Prod.ext hc (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  subst g
  apply cosetHit_iff.mpr
  exact ⟨(1 : preservedPhase).property.2, [], by simp, by simp⟩

theorem RowPull.sound {c : Fin 40320} {r bits : Nat} {pull : RowPull} {t : Turn}
    {ht : t ∈ phaseTwoMoves} (h : pull.Valid (phaseTwoTurn t ht)⁻¹)
    (prior : RowSound r (pull.corner c) bits) :
    RowSound (r + 1) c (pull.apply bits) := by
  intro g hc hb
  let a := phaseTwoTurn t ht
  have hstep := step_correct a⁻¹ g
  have hp : (PairedPhaseTwo.coords (a⁻¹ * g)).1 = pull.corner c := by
    rw [← hstep, ← h.corner, hc]
  rw [RowPull.apply_testBit h, hstep] at hb
  have hw := cosetHit_prepass (prior (a⁻¹ * g) hp hb) ht
  change CosetHit 1 (r + 1) (a * (a⁻¹ * g)).val at hw
  rwa [mul_inv_cancel_left] at hw

/-- The next row can keep old bits and add bits from recorded predecessors. -/
def gather (prior : Nat) (sources : List (RowPull × Nat)) : Nat :=
  sources.foldl (fun bits (pull, row) => bits ||| pull.apply row) prior

/-- The replay checks inclusion, so an offline certificate can discard unused states. -/
def checkRow (next prior : Nat) (sources : List (RowPull × Nat)) : Bool :=
  (next &&& gather prior sources) == next

theorem checkRow_sound {c : Fin 40320} {r next prior : Nat}
    {sources : List (RowPull × Nat)}
    (hprior : RowSound r c prior)
    (hs : ∀ source ∈ sources, ∃ (t : Turn) (ht : t ∈ phaseTwoMoves),
      source.1.Valid (phaseTwoTurn t ht)⁻¹ ∧ RowSound r (source.1.corner c) source.2)
    (hcheck : checkRow next prior sources = true) :
    RowSound (r + 1) c next := by
  have hg : RowSound (r + 1) c (gather prior sources) := by
    unfold gather
    apply List.foldlRecOn (motive := RowSound (r + 1) c)
    · exact hprior.mono (Nat.le_succ r)
    · intro row hr source hm
      obtain ⟨t, ht, hp, hb⟩ := hs source hm
      exact hr.or (RowPull.sound (ht := ht) hp hb)
  intro g hc hb
  have he := congrArg (fun bits : Nat => bits.testBit (bitIndex (PairedPhaseTwo.coords g).2.1 (PairedPhaseTwo.coords g).2.2))
    (beq_iff_eq.mp hcheck)
  rw [Nat.testBit_and, hb, Bool.true_and] at he
  exact hg g hc he

/-- A checked row provides solutions for the inverses of its reachable positions. -/
theorem RowSound.solvesInverse {c : Fin 40320} {radius bits : Nat}
    (h : RowSound radius c bits) (g : preservedPhase) (hc : (PairedPhaseTwo.coords g⁻¹).1 = c)
    (hb : bits.testBit (bitIndex (PairedPhaseTwo.coords g⁻¹).2.1 (PairedPhaseTwo.coords g⁻¹).2.2) = true) :
    SolvedBy radius g.val := by
  simpa only [Subgroup.coe_inv, inv_inv, one_mul] using (h g⁻¹ hc hb).2

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
