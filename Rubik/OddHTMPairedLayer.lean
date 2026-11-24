module

public import Rubik.OddHTMPairedPrepass
import Mathlib.Tactic

/-! Seed the paired bitmap by expanding a sparse frontier, then switch to
the whole-row prepass when the frontier grows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap

open PairedPhaseTwo

structure Transition where
  corner : Vector (Fin 40320) 40320
  edge : Vector (Fin 20160) 20160
  middle : Vector (Fin 24) 24

def transition (a : preservedPhase) : Transition :=
  let c := Vector.ofFn fun j => (corners a j).val
  let e := Vector.ofFn fun j => (edges a j).val
  ⟨Vector.ofFn fun i => Fin.ofNat 40320 (CosetBitmap.movedRank8 c i),
    Vector.ofFn fun i => Fin.ofNat 20160
      (CosetBitmap.movedRank8 e ⟨2 * i.val, by have := i.isLt; omega⟩ / 2),
    Vector.ofFn (middleStep a)⟩

@[inline] def Transition.apply (table : @& Transition) (q : Coordinates) : Coordinates :=
  (table.corner[q.1.val], table.edge[q.2.1.val], table.middle[q.2.2.val])

theorem transition_apply (a : preservedPhase) (q : Coordinates) :
    (transition a).apply q = step a q := by
  obtain ⟨c, e, m⟩ := q
  simp only [Transition.apply, transition, Vector.getElem_ofFn, Fin.eta, step, middleStep,
    CosetBitmap.movedRank8_perm, moveEdgePair, edgePairRepresentative, edgePairRank]
  congr 2 <;> apply Fin.ext <;> simp only [Fin.val_ofNat]
  · exact Nat.mod_eq_of_lt (Fin.isLt _)
  · have h (r : Fin (Nat.factorial 8)) : r.val / 2 % 20160 = r.val / 2 := by
      have hr : r.val < 40320 := r.isLt
      exact Nat.mod_eq_of_lt (by omega)
    exact h _

def transitions : List (Turn × Transition) :=
  phaseTwoMoves.attach.map fun t => (t.val, transition (phaseTwoTurn t.val t.property))

theorem transitions_spec (t : Turn) (table : Transition) (h : (t, table) ∈ transitions) :
    ∃ ht : t ∈ phaseTwoMoves, table = transition (phaseTwoTurn t ht) := by
  obtain ⟨move, _, he⟩ := List.mem_map.mp h
  have ht : move.val = t := congrArg Prod.fst he
  subst t
  exact ⟨move.property, congrArg Prod.snd he.symm⟩

structure Frontier where
  bitmap : ByteArray
  pending : Array Coordinates

def Frontier.sound (state : Frontier) (radius : Nat) : Prop :=
  Sound 1 radius state.bitmap ∧
  ∀ q ∈ state.pending, ∃ g : preservedPhase, PairedPhaseTwo.coords g = q ∧ CosetHit 1 radius g.val

def Frontier.add (state : Frontier) (q : Coordinates) : Frontier :=
  if rowMarked state.bitmap q then state else
    ⟨insert state.bitmap q, state.pending.push q⟩

private theorem add_sound {state : Frontier} {radius : Nat} {q : Coordinates}
    (h : state.sound radius)
    (hq : ∃ g : preservedPhase, PairedPhaseTwo.coords g = q ∧ CosetHit 1 radius g.val) :
    (state.add q).sound radius := by
  unfold Frontier.add
  split
  · exact h
  · obtain ⟨g, rfl, hg⟩ := hq
    refine ⟨insert_sound h.1 g hg, ?_⟩
    intro q hq
    rcases Array.mem_push.mp hq with hold | rfl
    · exact h.2 q hold
    · exact ⟨g, rfl, hg⟩

def Frontier.next (state : Frontier) : Frontier :=
  state.pending.foldl (fun acc q =>
    transitions.foldl (fun step (_, table) => step.add (table.apply q)) acc)
    ⟨state.bitmap, #[]⟩

private theorem next_sound {state : Frontier} {radius : Nat} (h : state.sound radius) :
    state.next.sound (radius + 1) := by
  rw [Frontier.next, ← Array.foldl_toList]
  refine List.foldlRecOn (motive := fun acc : Frontier => acc.sound (radius + 1)) _ _ ?_ ?_
  · refine ⟨?_, by simp⟩
    intro g hg
    obtain ⟨hs, hd⟩ := h.1 g hg
    exact ⟨hs, solvedBy_mono hd (Nat.le_succ _)⟩
  · intro acc ha q hq
    obtain ⟨g, rfl, hhit⟩ := h.2 q (by simpa using hq)
    refine List.foldlRecOn (motive := fun step : Frontier => step.sound (radius + 1)) _ _ ha ?_
    rintro step hs ⟨t, table⟩ ht
    obtain ⟨ht', rfl⟩ := transitions_spec t table ht
    apply add_sound hs
    refine ⟨phaseTwoTurn t ht' * g, ?_, cosetHit_prepass hhit ht'⟩
    rw [transition_apply, step_correct]

def initial (q : Coordinates) : Frontier := ⟨singleton q, #[q]⟩

private theorem initial_sound : (initial (PairedPhaseTwo.coords (1 : preservedPhase))).sound 0 := by
  have h : CosetHit 1 0 (1 : preservedPhase).val := by
    refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, [], by simp, ?_⟩
    simp
  refine ⟨singleton_sound 1 0 1 h, ?_⟩
  intro q hq
  have he : q = PairedPhaseTwo.coords (1 : preservedPhase) := by simpa [initial] using hq
  exact ⟨1, he.symm, h⟩

@[noinline] def seed (origin : Coordinates) (radius : Nat) : ByteArray :=
  (radius.fold (fun _ _ state => state.next) (initial origin)).bitmap

private theorem frontier_sound (radius : Nat) :
    (radius.fold (fun _ _ state => state.next) (initial (PairedPhaseTwo.coords (1 : preservedPhase)))).sound radius := by
  induction radius with
  | zero => simpa only [Nat.fold_zero] using initial_sound
  | succ n ih => simpa only [Nat.fold_succ] using next_sound ih

theorem seed_sound (radius : Nat) : Sound 1 radius (seed (PairedPhaseTwo.coords (1 : preservedPhase)) radius) :=
  (frontier_sound radius).1

def layer (radius : Nat) : ByteArray :=
  let k := min radius 8
  passes (seed (PairedPhaseTwo.coords (1 : preservedPhase)) k) (radius - k)

theorem layer_sound (radius : Nat) : Sound 1 radius (layer radius) := by
  unfold layer
  have h := passes_sound (seed_sound (min radius 8)) (radius - min radius 8)
  rwa [Nat.add_sub_of_le (Nat.min_le_left radius 8)] at h

end Rubik.Cube.Odd.HTM.PairedBitmap
