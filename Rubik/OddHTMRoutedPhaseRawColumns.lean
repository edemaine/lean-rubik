module

public import Rubik.OddHTMRoutedPhaseOrbitRows
public import Rubik.OddHTMRoutedPhaseSparse
public import Rubik.OddHTMKernelCosetRows
import Mathlib.Tactic

/-! Inversion and axial symmetry can separate the two members of a paired edge
column. Retaining the ordinary edge rank allows both members to be reused. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo Network

def rawEdgeRank (g : preservedPhase) : Fin 40320 := (permIndex 8) (edges g)

def RawColumnSound (radius : Nat) (corner : Fin 40320) (bits : Nat) : Prop :=
  ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = corner →
    bits.testBit (rawEdgeRank g).val = true → CosetHit 1 radius g.val

def RawCosetColumnSound (base : PositionPerm) (budget : Nat) (corner : Fin 40320) (bits : Nat) : Prop :=
  ∀ g : preservedPhase, (PairedPhaseTwo.coords g).1 = corner →
    bits.testBit (rawEdgeRank g).val = true → CosetHit base budget (g⁻¹).val

structure RawColumnRoute where
  stages : List BitRouteStage

structure RawColumnRoute.Valid (route : RawColumnRoute) (f : Fin 40320 → Fin 40320) : Prop where
  valid : ∀ s ∈ route.stages, s.valid = true
  bounds : ∀ s ∈ route.stages, s.lower <<< s.distance < 2 ^ 40320
  pull : ∀ e : Fin 40320, routeIndex route.stages e.val = (f e).val

def RawColumnRoute.apply (route : RawColumnRoute) (bits : Nat) : Nat :=
  applyRowsRoute 40320 1 route.stages bits

theorem RawColumnRoute.apply_testBit {route : RawColumnRoute} {f : Fin 40320 → Fin 40320}
    (valid : route.Valid f) (bits : Nat) (edge : Fin 40320) :
    (route.apply bits).testBit edge.val = bits.testBit (f edge).val := by
  have h := applyRowsRoute_testBit 40320 1 route.stages valid.valid valid.bounds bits 0 edge.val
    (by decide) edge.isLt
  simpa only [RawColumnRoute.apply, Nat.mul_zero, Nat.zero_add, valid.pull] using h

theorem RawColumnSound.orbit {radius : Nat} {corner : Fin 40320} {bits : Nat}
    {route : RawColumnRoute} {a : Fin 16} {invert : Bool}
    (valid : route.Valid (orbitRawEdgePull a invert))
    (source : RawColumnSound radius (orbitCornerPull a invert corner) bits) :
    RawColumnSound radius corner (route.apply bits) := by
  intro g hc hit
  rw [route.apply_testBit valid, rawEdgeRank, ← phaseRowOrbit_edge a invert g] at hit
  apply phaseRowOrbit_hit (a := a) (invert := invert)
  exact source _ (by rw [phaseRowOrbit_corner, hc]) hit

def rawEdgeMul (a : preservedPhase) (e : Fin 40320) : Fin 40320 :=
  (permIndex 8) (edges a * (permIndex 8).symm e)

private theorem rawEdgeRank_mul (a g : preservedPhase) :
    rawEdgeRank (a * g) = rawEdgeMul a (rawEdgeRank g) := by
  unfold rawEdgeRank rawEdgeMul
  rw [map_mul, Equiv.symm_apply_apply]

theorem RawColumnSound.prepass {r bits : Nat} {c : Fin 40320} {route : RawColumnRoute}
    {t : Turn} {ht : t ∈ phaseTwoMoves}
    (valid : route.Valid (rawEdgeMul (phaseTwoTurn t ht)⁻¹))
    (prior : RawColumnSound r (step (phaseTwoTurn t ht)⁻¹ (c, 0, 0)).1 bits) :
    RawColumnSound (r + 1) c (route.apply bits) := by
  intro g hc marked
  let a := phaseTwoTurn t ht
  have hcorner : (PairedPhaseTwo.coords (a⁻¹ * g)).1 = (step a⁻¹ (c, 0, 0)).1 := by
    rw [← step_correct]
    simp only [step, hc]
    rfl
  rw [route.apply_testBit valid, ← rawEdgeRank_mul] at marked
  have solved := cosetHit_prepass (prior (a⁻¹ * g) hcorner marked) ht
  change CosetHit 1 (r + 1) (a * (a⁻¹ * g)).val at solved
  rwa [mul_inv_cancel_left] at solved

theorem RawColumnSound.translate {base : PositionPerm} {depth radius bits : Nat} {c : Fin 40320}
    {route : RawColumnRoute} {a : preservedPhase}
    (entry : CosetHit base depth a.val) (valid : route.Valid (rawEdgeMul a))
    (row : RawColumnSound radius (step a (c, 0, 0)).1 bits) :
    RawCosetColumnSound base (depth + radius) c (route.apply bits) := by
  intro g hc marked
  have hcorner : (PairedPhaseTwo.coords (a * g)).1 = (step a (c, 0, 0)).1 := by
    rw [← step_correct]
    simp only [step, hc]
    rfl
  rw [route.apply_testBit valid, ← rawEdgeRank_mul] at marked
  apply cosetHit_of_translated_ball (g := g⁻¹) entry
  simpa only [inv_inv] using row (a * g) hcorner marked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
