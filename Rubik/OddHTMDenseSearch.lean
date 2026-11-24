module

public import Rubik.OddHTMDenseBitmap
public import Rubik.OddHTMFastSearch
import Mathlib.Tactic

/-! Stream verified search hits directly into the factorial-indexed bitmap. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def cubeTurn (t : Turn) : cubeGroup :=
  ⟨action t, Subgroup.subset_closure (List.mem_map_of_mem (mem_turns t))⟩

structure DenseSearchState where
  position : cubeGroup
  key : ArrayPhaseKey
  key_eq : key = (phaseOne position.val).toArray

def DenseSearchState.ofPosition (p : cubeGroup) : DenseSearchState :=
  ⟨p, (phaseOne p.val).toArray, rfl⟩

theorem searchPull_eq {entry : Turn × Array ℕ} (h : entry ∈ searchPulls) :
    entry.2 = phasePull entry.1 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  rfl

def DenseSearchState.step (s : DenseSearchState) (entry : {e // e ∈ searchPulls}) :
    DenseSearchState where
  position := cubeTurn entry.val.1 * s.position
  key := pullPhaseKey entry.val.2 s.key
  key_eq := by
    rw [searchPull_eq entry.property, s.key_eq, pullPhaseKey_eq, phaseStep_effect]
    rfl

def DenseSearchState.goal (s : DenseSearchState) (h : s.key = (phaseOne 1).toArray) :
    preservedPhase :=
  ⟨s.position.val, s.position.property, phaseOne_solved_iff.mp (by
    rw [s.key_eq] at h
    simpa only [List.toList_toArray] using congrArg Array.toList h)⟩

namespace CosetBitmap

def foldPhaseHits {A : Type} (estimate : PhaseKey → ℕ)
    (mark : A → preservedPhase → A) : ℕ → Option Turn → DenseSearchState → A → A
  | 0, _, s, acc =>
    if h : s.key = (phaseOne 1).toArray then mark acc (s.goal h) else acc
  | n + 1, previous, s, acc =>
    if estimate s.key.toList ≤ n + 1 then
      (searchPulls.attach.filter fun entry => previous.all fun prev => decide (Next prev entry.val.1)).foldl
        (fun out entry => foldPhaseHits estimate mark n (some entry.val.1) (s.step entry) out) acc
    else acc

theorem foldPhaseHits_sound {A : Type} (estimate : PhaseKey → ℕ) (mark : A → preservedPhase → A)
    (valid : A → Prop) {p : PositionPerm} {k : ℕ}
    (hmark : ∀ acc g, valid acc → CosetHit p k g.val → valid (mark acc g))
    (n : ℕ) (previous : Option Turn) (s : DenseSearchState) (path : List Turn)
    (hp : eval action path * p = s.position.val) (hlen : path.length + n ≤ k)
    {acc : A} (hb : valid acc) : valid (foldPhaseHits estimate mark n previous s acc) := by
  induction n generalizing previous s path acc with
  | zero =>
    unfold foldPhaseHits
    split
    · rename_i hgoal
      apply hmark _ _ hb
      exact cosetHit_iff.mpr ⟨(s.goal hgoal).property.2, path, by omega, hp⟩
    · exact hb
  | succ n ih =>
    unfold foldPhaseHits
    split
    · refine List.foldlRecOn _ _ hb ?_
      intro acc hacc entry _
      apply ih (some entry.val.1) (s.step entry) (path ++ [entry.val.1]) _ _ hacc
      · rw [eval_append, mul_assoc, hp]
        simp only [eval_cons, eval_nil, one_mul]
        rfl
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · exact hb

def foldDenseSearch (estimate : PhaseKey → ℕ) :
    ℕ → Option Turn → DenseSearchState → ByteArray → ByteArray :=
  foldPhaseHits estimate fun bytes g => insert bytes (denseRank g).val

theorem foldDenseSearch_sound (estimate : PhaseKey → ℕ) {p : PositionPerm} {k : ℕ}
    (n : ℕ) (previous : Option Turn) (s : DenseSearchState) (path : List Turn)
    (hp : eval action path * p = s.position.val) (hlen : path.length + n ≤ k)
    {bytes : ByteArray} (hb : DenseSound p k bytes) :
    DenseSound p k (foldDenseSearch estimate n previous s bytes) :=
  foldPhaseHits_sound estimate _ (DenseSound p k)
    (fun _ g h hhit => denseInsert_sound h g hhit) n previous s path hp hlen hb

def denseSeed (estimate : PhaseKey → ℕ) (p : cubeGroup) : ℕ → ByteArray
  | 0 => foldDenseSearch estimate 0 none (.ofPosition p) (zeroBytes 2438553600)
  | n + 1 => foldDenseSearch estimate (n + 1) none (.ofPosition p) (denseSeed estimate p n)

theorem denseSeed_sound (estimate : PhaseKey → ℕ) (p : cubeGroup) (n : ℕ) :
    DenseSound p.val n (denseSeed estimate p n) := by
  have h (n : ℕ) (bytes : ByteArray) (hb : DenseSound p.val n bytes) :
      DenseSound p.val n (foldDenseSearch estimate n none (.ofPosition p) bytes) :=
    foldDenseSearch_sound estimate n none _ [] (by simp [DenseSearchState.ofPosition]) (by simp) hb
  induction n with
  | zero => exact h 0 _ (denseEmpty_sound _ _)
  | succ n ih => exact h (n + 1) _ (ih.mono (Nat.le_succ n))

end CosetBitmap

end Rubik.Cube.Odd.HTM
