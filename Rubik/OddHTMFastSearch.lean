module

public import Rubik.OddHTMPruning
public import Rubik.OddHTMVerify
import Mathlib.Tactic

/-! Carry the phase-one coloring through the search. A node now reads a
precomputed permutation of the 54 labels in place of evaluating the full
position on all stickers again. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

abbrev ArrayPhaseKey := Array (Option Axis)

def phasePull (t : Turn) : Array ℕ :=
  (referenceStickers.map fun s => referenceStickers.idxOf ((action t).symm s)).toArray

def pullPhaseKey (pull : Array ℕ) (key : ArrayPhaseKey) : ArrayPhaseKey :=
  pull.map fun i => key[i]?.getD none

theorem pullPhaseKey_eq (t : Turn) (key : PhaseKey) :
    pullPhaseKey (phasePull t) key.toArray = (phaseStep t key).toArray := by
  simp only [pullPhaseKey, phasePull, List.map_toArray, List.map_map, Function.comp_def,
    List.getElem?_toArray, phaseStep]

def searchPulls : List (Turn × Array ℕ) := turns.map fun t => (t, phasePull t)

def foldArraySearch {A : Type} (estimate : PhaseKey → ℕ) (emit : A → PositionPerm → A)
    (pulls : List (Turn × Array ℕ)) (goal : ArrayPhaseKey) :
    ℕ → Option Turn → PositionPerm → ArrayPhaseKey → A → A
  | 0, _, p, key, acc => if key = goal then emit acc p else acc
  | n + 1, previous, p, key, acc =>
    if estimate key.toList ≤ n + 1 then
      (pulls.filter fun entry => previous.all fun prev => decide (Next prev entry.1)).foldl
        (fun acc (t, pull) => foldArraySearch estimate emit pulls goal n (some t)
          (action t * p) (pullPhaseKey pull key) acc) acc
    else acc

def foldFastSearch {A : Type} (estimate : PhaseKey → ℕ) (emit : A → PositionPerm → A)
    (n : ℕ) (previous : Option Turn) (p : PositionPerm) (acc : A) : A :=
  foldArraySearch estimate emit searchPulls (phaseOne 1).toArray
    n previous p (phaseOne p).toArray acc

private theorem searchPulls_filter (previous : Option Turn) :
    searchPulls.filter (fun entry => previous.all fun prev => decide (Next prev entry.1)) =
      (turns.filter fun t => previous.all fun prev => decide (Next prev t)).map
        (fun t => (t, phasePull t)) := by
  simp only [searchPulls, List.filter_map, Function.comp_def]

theorem foldFastSearch_eq {A : Type} (estimate : PhaseKey → ℕ) (emit : A → PositionPerm → A)
    (n : ℕ) (previous : Option Turn) (p : PositionPerm) (acc : A) :
    foldFastSearch estimate emit n previous p acc = foldSearch estimate emit n previous p acc := by
  induction n generalizing previous p acc with
  | zero =>
    have h : (phaseOne p).toArray = (phaseOne 1).toArray ↔ phaseOne p = phaseOne 1 := by
      constructor
      · intro h
        simpa only [List.toList_toArray] using congrArg Array.toList h
      · exact congrArg List.toArray
    simp only [foldFastSearch, foldArraySearch, foldSearch, h]
  | succ n ih =>
    simp only [foldFastSearch, foldArraySearch, foldSearch]
    split
    · rw [searchPulls_filter, List.foldl_map]
      congr 1
      funext a t
      rw [pullPhaseKey_eq, phaseStep_effect]
      exact ih (some t) (action t * p) a
    · rfl

namespace CosetBitmap

/-- The faster traversal sees the same hits as the original checker. -/
def fastSeed (chain : StabilizerChain) (estimate : PhaseKey → ℕ) (p : PositionPerm) :
    ℕ → ByteArray
  | 0 => foldFastSearch estimate (insertHit chain) 0 none p (empty chain.order)
  | n + 1 => foldFastSearch estimate (insertHit chain) (n + 1) none p (fastSeed chain estimate p n)

theorem fastSeed_eq (chain : StabilizerChain) (estimate : PhaseKey → ℕ)
    (p : PositionPerm) (n : ℕ) :
    fastSeed chain estimate p n = seed chain estimate p n := by
  induction n with
  | zero => simp only [fastSeed, seed, foldFastSearch_eq]
  | succ n ih => simp only [fastSeed, seed, foldFastSearch_eq, ih]

end CosetBitmap

def checkFastCoset (estimate : PhaseKey → ℕ) (k : ℕ) (job : CosetJob) : Bool :=
  if job.searchDepth + job.passes ≤ k then
    let p := job.position
    let seed := CosetBitmap.fastSeed phaseTwoChain estimate p job.searchDepth
    let passes := CosetBitmap.prepasses phaseTwoChain seed job.passes
    let all := CosetBitmap.markHits phaseTwoChain passes (CosetBitmap.residualHits p k job.residual)
    CosetBitmap.full all phaseTwoChain.order
  else false

theorem checkFastCoset_eq (estimate : PhaseKey → ℕ) (k : ℕ) (job : CosetJob) :
    checkFastCoset estimate k job = checkCoset estimate k job := by
  simp only [checkFastCoset, checkCoset, CosetBitmap.fastSeed_eq]

end Rubik.Cube.Odd.HTM
