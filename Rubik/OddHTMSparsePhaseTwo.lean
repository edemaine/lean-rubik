module

public import Rubik.OddHTMPackedWindow
public import Rubik.OddHTMRowInsert
import Mathlib.Tactic

/-! Grow the first phase-two layers by visiting the frontier. The number of
reachable coordinates in these layers is much smaller than the bitmap. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open CosetBitmap

namespace SparsePhaseTwo

structure State where
  bitmap : ByteArray
  frontier : Array DensePhaseTwo

private def reached (k : Nat) (q : DensePhaseTwo) : Prop :=
  ∃ g : preservedPhase, rowCoords g = q ∧ CosetHit 1 k g.val

private def State.soundAt (state : State) (k : Nat) : Prop :=
  RowSound 1 k state.bitmap ∧ ∀ q ∈ state.frontier, reached k q

def add (state : State) (q : DensePhaseTwo) : State :=
  if rowMarked state.bitmap q then state
  else ⟨CosetBitmap.insert state.bitmap (rowBitIndex q), state.frontier.push q⟩

private theorem add_sound {state : State} {k : Nat} {q : DensePhaseTwo}
    (hs : state.soundAt k) (hq : reached k q) : (add state q).soundAt k := by
  unfold add
  split
  · exact hs
  · obtain ⟨g, hg, hit⟩ := hq
    refine ⟨?_, ?_⟩
    · simpa only [insertRowHit, hg] using insertRowHit_sound hs.1 g hit
    · intro u hu
      rcases Array.mem_push.mp hu with hu | rfl
      · exact hs.2 u hu
      · exact ⟨g, hg, hit⟩

def rankSteps {α : Type} (codec : α ≃ Fin 8) (move : Equiv.Perm α) : Vector (Fin 40320) 40320 :=
  let images := Vector.ofFn fun i => (codec.permCongr move i).val
  Vector.ofFn fun i =>
    ⟨movedRank8 images i, (movedRank8_congr codec move i).symm ▸
      ((codec.permCongr.trans (permIndex 8)) (move * (codec.permCongr.trans (permIndex 8)).symm i)).isLt⟩

set_option maxRecDepth 1024 in
private theorem rankSteps_eq {α : Type} (codec : α ≃ Fin 8) (move : Equiv.Perm α) :
    rankSteps codec move = Vector.ofFn fun i =>
      (codec.permCongr.trans (permIndex 8)) (move * (codec.permCongr.trans (permIndex 8)).symm i) := by
  unfold rankSteps
  apply congrArg (fun f : Fin 40320 → Fin 40320 => Vector.ofFn f)
  funext i
  apply Fin.ext
  exact movedRank8_congr codec move i

def fastTransition (move : preservedPhase) : DenseTransition :=
  ⟨rankSteps phaseCornerIndex (markedPermutation move 3 .y),
    rankSteps phaseEdgeIndex (markedPermutation move 2 .y),
    Vector.ofFn (denseMiddleStep move)⟩

private theorem fastTransition_eq (move : preservedPhase) :
    fastTransition move = denseTransition move := by
  simp only [fastTransition, rankSteps_eq]
  rfl

def fastTransitions : List (Turn × DenseTransition) :=
  phaseTwoMoves.attach.map fun t => (t.val, fastTransition (phaseTwoTurn t.val t.property))

private theorem fastTransitions_eq : fastTransitions = phaseTwoTransitions := by
  simp only [fastTransitions, phaseTwoTransitions, fastTransition_eq]

def next (state : State) : State :=
  state.frontier.foldl (fun acc q =>
    fastTransitions.foldl (fun step (_, table) => add step (table.apply q)) acc)
    ⟨state.bitmap, #[]⟩

private theorem next_sound {state : State} {k : Nat} (h : state.soundAt k) :
    (next state).soundAt (k + 1) := by
  rw [next, ← Array.foldl_toList, fastTransitions_eq]
  refine List.foldlRecOn (motive := fun acc : State => acc.soundAt (k + 1)) _ _ ?_ ?_
  · exact ⟨h.1.mono (Nat.le_succ k), by simp⟩
  · intro acc ha q hq
    obtain ⟨g, rfl, hhit⟩ := h.2 q (by simpa using hq)
    refine List.foldlRecOn (motive := fun step : State => step.soundAt (k + 1)) _ _ ha ?_
    rintro step hstep ⟨t, table⟩ ht
    obtain ⟨ht', rfl⟩ := phaseTwoTransitions_spec t table ht
    apply add_sound hstep
    refine ⟨phaseTwoTurn t ht' * g, ?_, cosetHit_prepass hhit ht'⟩
    rw [denseTransition_correct]
    exact (denseStep_correct (phaseTwoTurn t ht') g).symm

def initial (q : DensePhaseTwo) : State :=
  ⟨rowSingleton q, #[q]⟩

private theorem initial_sound : (initial (rowCoords (1 : preservedPhase))).soundAt 0 := by
  have h : CosetHit 1 0 (1 : preservedPhase).val := by
    refine cosetHit_iff.mpr ⟨(1 : preservedPhase).property.2, [], by simp, ?_⟩
    simp
  refine ⟨rowSingleton_sound 1 0 1 h, ?_⟩
  intro q hq
  have he : q = rowCoords (1 : preservedPhase) := by simpa [initial] using hq
  exact ⟨1, he.symm, h⟩

/-- Keep the start coordinate as an argument so the initial bitmap can be
released after the frontier pass. -/
@[noinline] def seed (origin : DensePhaseTwo) (radius : Nat) : ByteArray :=
  (radius.fold (fun _ _ state => next state) (initial origin)).bitmap

private theorem passes_sound (radius : Nat) :
    (radius.fold (fun _ _ state => next state) (initial (rowCoords (1 : preservedPhase)))).soundAt radius := by
  induction radius with
  | zero => simpa only [Nat.fold_zero] using initial_sound
  | succ k ih => simpa only [Nat.fold_succ] using next_sound ih

theorem seed_sound (radius : Nat) : RowSound 1 radius (seed (rowCoords (1 : preservedPhase)) radius) :=
  (passes_sound radius).1

def layer (radius : Nat) : ByteArray :=
  let k := min radius 8
  parallelRowPasses fastPhaseTwoRowPulls (seed (rowCoords (1 : preservedPhase)) k) (radius - k)

theorem layer_sound (radius : Nat) : RowSound 1 radius (layer radius) := by
  unfold layer
  rw [fastPhaseTwoRowPulls_eq]
  have h := parallelRowPasses_sound (seed_sound (min radius 8)) (radius - min radius 8)
  rwa [Nat.add_sub_of_le (Nat.min_le_left radius 8)] at h

def extend (budget : Nat) (prior : PackedLayerWindow) : PackedLayerWindow :=
  let radius := prior.main.radius + 1
  let bitmap := gatherRowsParallel fastPhaseTwoRowPulls prior.main.bitmap
  ⟨⟨budget - radius, radius, bitmap⟩, prior.layers⟩

/-- Build a consecutive range of dense layers from a sparse start. -/
def window (budget start n : Nat) : PackedLayerWindow :=
  n.fold (fun _ _ prior => extend budget prior) ⟨⟨budget - start, start, layer start⟩, []⟩

theorem window_spec {budget start n : Nat} (h : start + n ≤ budget) :
    let out := window budget start n
    out.main.radius = start + n ∧ out.main.entryDepth + out.main.radius = budget ∧
      ∀ l ∈ out.layers, l.valid budget := by
  induction n with
  | zero =>
    simp only [window, Nat.fold_zero, Nat.add_zero, PackedLayerWindow.layers, List.mem_singleton]
    have hb : budget - start + start = budget := Nat.sub_add_cancel (by omega)
    exact ⟨trivial, hb, fun l he => he.symm ▸ ⟨layer_sound start, hb.le⟩⟩
  | succ n ih =>
    let prior := window budget start n
    obtain ⟨hr, _, hs⟩ := ih (by omega)
    change prior.main.radius = start + n at hr
    have hb : budget - (prior.main.radius + 1) + (prior.main.radius + 1) = budget :=
      Nat.sub_add_cancel (by omega)
    have hmain := (hs prior.main (List.mem_cons_self)).1
    have hnext := gatherRowsParallel_sound hmain
    rw [← fastPhaseTwoRowPulls_eq] at hnext
    simp only [window, Nat.fold_succ]
    change (extend budget prior).main.radius = start + (n + 1) ∧
      (extend budget prior).main.entryDepth + (extend budget prior).main.radius = budget ∧
      ∀ l ∈ (extend budget prior).layers, l.valid budget
    refine ⟨by simp only [extend, hr, Nat.add_assoc], hb, ?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with he | he
    · exact he.symm ▸ ⟨hnext, hb.le⟩
    · exact hs l he

end SparsePhaseTwo
end Rubik.Cube.Odd.HTM
