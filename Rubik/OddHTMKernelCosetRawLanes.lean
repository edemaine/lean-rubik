module

public import Rubik.OddHTMKernelCosetColumnSources
public import Rubik.OddHTMRoutedPhaseRawMixed

/-! Transfer partial subgroup lanes through a recorded coset entry. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 8192
def CosetColumnSource.lane {n : Nat} (source : CosetColumnSource n)
    (entries : Fin n → CosetEntryWord) (lane : Fin 24) : Fin 24 :=
  let moved := (step (routedPhaseWord (entries source.entry).shift) (0, 0, lane)).2.2
  orbitMiddlePull source.axis source.invert moved

def CosetColumnSource.pullLane {n : Nat} (source : CosetColumnSource n)
    (entries : Fin n → CosetEntryWord) (route : Fin n → RawColumnRoute)
    (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24) : Nat :=
  (route source.entry).apply
    ((phaseRawOrbitRoute source.axis source.invert).apply
      ((prior source.entry source.anchor).get (source.lane entries lane)))

def RawCosetLaneSound (base : PositionPerm) (budget : Nat) (corner : Fin 40320)
    (bits : Fin 24 → Nat) : Prop :=
  ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = corner →
    (bits (PairedPhaseTwo.coords g).2.2).testBit (rawEdgeRank g).val = true → CosetHit base budget (g⁻¹).val

private theorem entryLane_sound {base : PositionPerm} {depth radius : Nat} {a : preservedPhase}
    {route : RawColumnRoute} {pulled : Fin 24 → Nat} {corner mapped : Fin 40320}
    (entry : CosetHit base depth a.val)
    (edge : route.Valid (rawEdgeMul a))
    (mappedEq : (step a (corner, 0, 0)).1 = mapped)
    (row : RawLaneSound radius mapped (Vector.ofFn pulled)) :
    RawCosetLaneSound base (depth + radius) corner (fun lane =>
      route.apply (pulled (step a (0, 0, lane)).2.2)) := by
  intro g hc marked
  have movedCorner : (PairedPhaseTwo.coords (a * g)).1 = mapped := by
    rw [← step_correct]
    change (permIndex 8) (corners a * (permIndex 8).symm (PairedPhaseTwo.coords g).1) = mapped
    rw [hc]
    exact mappedEq
  have movedMiddle : (PairedPhaseTwo.coords (a * g)).2.2 =
      (step a (0, 0, (PairedPhaseTwo.coords g).2.2)).2.2 := by
    change (permIndex 4) (middle (a * g)) =
      (permIndex 4) (middle a * (permIndex 4).symm ((permIndex 4) (middle g)))
    rw [map_mul, Equiv.symm_apply_apply]
  have movedEdge : rawEdgeRank (a * g) = rawEdgeMul a (rawEdgeRank g) := by
    unfold rawEdgeRank rawEdgeMul
    rw [map_mul, Equiv.symm_apply_apply]
  let bits := pulled (step a (0, 0, (PairedPhaseTwo.coords g).2.2)).2.2
  have inherited : bits.testBit (rawEdgeMul a (rawEdgeRank g)).val = true :=
    (route.apply_testBit edge bits (rawEdgeRank g)).symm.trans marked
  have h : CosetHit 1 radius (a * g).val := by
    apply row (a * g) movedCorner
    rw [Vector.getElem_ofFn, Fin.eta, movedMiddle, movedEdge]
    exact inherited
  exact cosetHit_of_translated_ball (g := g⁻¹) entry (by simpa only [inv_inv] using h)

theorem CosetColumnSource.sound_lane {n radius budget : Nat} {entries : Fin n → CosetEntryWord}
    {base : PositionPerm} {route : Fin n → RawColumnRoute} {prior : Fin n → Fin 40320 → RawLanes}
    {source : CosetColumnSource n} {corner : Fin 40320}
    (entry : CosetHit base (entries source.entry).moves.length (routedPhaseWord (entries source.entry).shift).val)
    (fit : (entries source.entry).moves.length + radius ≤ budget)
    (edge : (route source.entry).Valid (rawEdgeMul (routedPhaseWord (entries source.entry).shift)))
    (rows : ∀ c, RawLaneSound radius c (prior source.entry c))
    (checked : source.check entries corner = true) :
    RawCosetLaneSound base budget corner (source.pullLane entries route prior) := by
  let a := routedPhaseWord (entries source.entry).shift
  obtain ⟨entryCorner, orbitCorner⟩ := Bool.and_eq_true_iff.mp checked
  have entryRank : (step a (corner, 0, 0)).1 = source.mappedCorner := by
    rw [← routedCornerImage_correct]
    exact beq_iff_eq.mp entryCorner
  have anchor := checkOrbitCorner_sound orbitCorner
  have row : RawLaneSound radius (orbitCornerPull source.axis source.invert source.mappedCorner)
      (prior source.entry source.anchor) := anchor.symm ▸ rows source.anchor
  let pulled := fun lane => (phaseRawOrbitRoute source.axis source.invert).apply
    ((prior source.entry source.anchor).get (orbitMiddlePull source.axis source.invert lane))
  have oriented : RawLaneSound radius source.mappedCorner (Vector.ofFn pulled) := by
    intro g hc marked
    apply RawLaneSound.orbit_lane source.axis source.invert g hc row
    simpa only [Vector.getElem_ofFn, Fin.eta, pulled] using marked
  have sound : RawCosetLaneSound base ((entries source.entry).moves.length + radius) corner
      (source.pullLane entries route prior) := entryLane_sound entry edge entryRank oriented
  intro g hc marked
  have hit := sound g hc marked
  exact ⟨hit.1, solvedBy_mono hit.2 fit⟩

def cosetLaneUnion {n : Nat} (entries : Fin n → CosetEntryWord) (route : Fin n → RawColumnRoute)
    (prior : Fin n → Fin 40320 → RawLanes) (lane : Fin 24) : List (CosetColumnSource n) → Nat
  | [] => 0
  | source :: rest => source.pullLane entries route prior lane ||| cosetLaneUnion entries route prior lane rest

theorem cosetLaneUnion_sound {n budget : Nat} {base : PositionPerm}
    {entries : Fin n → CosetEntryWord} {radius : Fin n → Nat}
    {route : Fin n → RawColumnRoute} {prior : Fin n → Fin 40320 → RawLanes}
    {sources : List (CosetColumnSource n)} {corner : Fin 40320}
    (entriesHit : ∀ j, CosetHit base (entries j).moves.length (routedPhaseWord (entries j).shift).val)
    (fit : ∀ j, (entries j).moves.length + radius j ≤ budget)
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (entries j).shift)))
    (rows : ∀ j c, RawLaneSound (radius j) c (prior j c))
    (checked : sources.all (fun s => s.check entries corner) = true) :
    RawCosetLaneSound base budget corner (fun lane => cosetLaneUnion entries route prior lane sources) := by
  induction sources with
  | nil =>
    intro g _ marked
    simp [cosetLaneUnion] at marked
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    have sound := CosetColumnSource.sound_lane (entriesHit first.entry) (fit first.entry)
      (move first.entry) (rows first.entry) head
    intro g hc marked
    simp only [cosetLaneUnion, Nat.testBit_or] at marked
    exact (Bool.or_eq_true_iff.mp marked).elim (sound g hc) (ih tail g hc)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
