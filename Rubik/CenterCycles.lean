module

public import Rubik.BatchCertificate
public import Rubik.CenterLocality
public import Rubik.Physical61Data
public meta import Rubik.Physical61Data
public meta import Rubik.BatchCertificate
public meta import Rubik.Greedy
import Mathlib.Tactic

/-! Generation and certification of the usable 3-cycles of Table 4.1. -/

@[expose] public section

namespace Rubik.Cube

abbrev CenterTriple := Fin 24 × Fin 24 × Fin 24

def usableTriple (t : CenterTriple) : Bool :=
  decide (t.1 < t.2.1) && decide (t.1 < t.2.2) && (t.2.1 != t.2.2) &&
    !(t.1.val / 4 == t.2.1.val / 4 && t.1.val / 4 == t.2.2.val / 4)

def usableCenterTriples : List CenterTriple := do
  let a ← List.finRange 24
  let b ← List.finRange 24
  let c ← List.finRange 24
  let t := (a, b, c)
  if usableTriple t then [t] else []

theorem usableCenterTriples_length : usableCenterTriples.length = 4000 := by
  decide +native

def canonicalTriple (a b c : Fin 24) : CenterTriple :=
  if a ≤ b ∧ a ≤ c then (a, b, c)
  else if b ≤ c then (b, c, a) else (c, a, b)

def axisNumber : Axis → ℕ
  | .x => 0
  | .y => 1
  | .z => 2

def numberAxis : ℕ → Axis
  | 0 => .x
  | 1 => .y
  | _ => .z

/-- All signed permutations of the cube axes. For a reflection the two
depth labels are exchanged to return the image to the same center orbit. -/
def centerVariantsUsing (bases : List (List (Move 2))) : List (List (Move 2)) := do
  let axes ← ([0, 1, 2] : List ℕ).permutations
  let nx ← [false, true]
  let ny ← [false, true]
  let nz ← [false, true]
  let flipped := #[nx, ny, nz]
  let x := axes[0]?.getD 0
  let y := axes[1]?.getD 1
  let z := axes[2]?.getD 2
  let odd := (decide (x > y) ^^ decide (x > z)) ^^ decide (y > z)
  let mirror := ((nx ^^ ny) ^^ nz) ^^ odd
  let faces := ((List.range 6).map fun i =>
    let (axis, side) := speffzFace i
    let k := axisNumber axis
    (faceIndex (numberAxis (axes[k]?.getD 0), side ^^ flipped[k]?.getD false)).val).toArray
  let base ← bases
  let word := base.map fun move =>
    let (a, (d, side), q) := reorient faces move
    if mirror then
      inverse (a, (if d = 0 then 0 else if d = 1 then 2 else 1, side), q)
    else (a, (d, side), q)
  [word, undo inverse word]

def centerVariants : List (List (Move 2)) := centerVariantsUsing representatives

def centerOuterTurns : List (Move 2) := do
  let face ← (List.range 6).map speffzFace
  let suffix ← [Suffix.clockwise, Suffix.half, Suffix.counterclockwise]
  [singmaster face 0 suffix]

def centerSetups : List (List (Move 2)) :=
  [[]] ++ centerOuterTurns.map List.singleton ++
    centerOuterTurns.flatMap (fun a => centerOuterTurns.map (fun b => [a, b]))

def referenceAction (p : Equiv.Perm (Sticker 2)) (i : Fin 24) : Fin 24 :=
  let s := p (speffz 1 2 i)
  ((List.finRange 24).find? (fun j => (speffz 1 2 j).val == s.val)).getD i

def quarterCount : Angle → ℕ
  | .positive => 1
  | .half => 2
  | .negative => 3

def mergeAngles (a b : Angle) : Option Angle :=
  match (quarterCount a + quarterCount b) % 4 with
  | 1 => some .positive
  | 2 => some .half
  | 3 => some .negative
  | _ => none

/-- Merge successive turns of the same slice before checking the word. -/
def mergeSliceTurns (w : List (Move 2)) : List (Move 2) :=
  (w.foldl (fun acc move => match acc with
    | [] => [move]
    | head :: rest =>
      if move.1 = head.1 ∧ move.2.1 = head.2.1 then
        match mergeAngles head.2.2 move.2.2 with
        | some angle => (move.1, move.2.1, angle) :: rest
        | none => rest
      else move :: acc) []).reverse

def isTargetOrbit (s : Sticker 4) : Bool :=
  (List.finRange 24).any (fun i => s.val == (speffz 1 2 i).val)

def checkCenterCycle (t : CenterTriple) (w : List (Move 2)) (limit : ℕ := 12) : Bool :=
  let p := cycle t.1 t.2.1 t.2.2
  let largeWord := w.map (mapMove (instantiateDepth (m := 4) 1 2))
  decide (w.length ≤ limit) &&
    (List.finRange 24).all (fun i =>
      (eval permutation w (speffz 1 2 i)).val == (speffz (m := 2) 1 2 (p i)).val) &&
    (((moved largeWord).filter fun s => isTargetOrbit s = false).card == 0)

/-- Generate words by signed axis permutations, inversion, and outer setup turns. -/
def centerCycleWordsUsing (variants : List (List (Move 2))) (limit : ℕ) :
    Std.HashMap CenterTriple (List (Move 2)) := Id.run do
  let setups := centerSetups.map fun u =>
    (u, ((List.finRange 24).map (referenceAction (eval permutation u))).toArray)
  let mut table := (∅ : Std.HashMap CenterTriple (List (Move 2)))
  for word in variants do
    let p := eval permutation word
    let shifted := (List.finRange 24).filter fun i => (p (speffz 1 2 i)).val != (speffz 1 2 i).val
    if let [a, _, _] := shifted then
      let b := referenceAction p a
      let c := referenceAction p b
      for (u, action) in setups do
        let t := canonicalTriple (action[a.val]?.getD a) (action[b.val]?.getD b)
          (action[c.val]?.getD c)
        if usableTriple t && !table.contains t then
          let candidate := mergeSliceTurns (undo inverse u ++ word ++ u)
          if candidate.length ≤ limit then
            table := table.insert t candidate
  return table

def centerCycleWords : Std.HashMap CenterTriple (List (Move 2)) :=
  centerCycleWordsUsing centerVariants 13

/-- The six commutators of Table 4.1 cover every usable center cycle. -/
theorem centerCycles_from_commutators_check :
    usableCenterTriples.all (fun t => checkCenterCycle t (centerCycleWords[t]?.getD []) 13) =
      true := by
  decide +native

/-- An eleven-turn seed for the opposite-face diagonal case from the paper's
supplementary bigseed.algs (rokicki/brob-paper-data, 41343d6). -/
def oppositeDiagonalSeed : List (Move 2) :=
  (parseReferenceWord "2F2 L 3U2 L 2B2 L' 3U2 L 2B2 L2 2F2").getD []

def shortCenterCycleWords : Std.HashMap CenterTriple (List (Move 2)) :=
  centerCycleWordsUsing (centerVariants ++ centerVariantsUsing [oppositeDiagonalSeed]) 12

def centerCycleWord (t : CenterTriple) : List (Move 2) := shortCenterCycleWords[t]?.getD []

theorem centerCycles_check :
    usableCenterTriples.all (fun t => checkCenterCycle t (centerCycleWord t)) = true := by
  decide +native

theorem centerCycleWord_correct (t : CenterTriple) (ht : usableTriple t = true) :
    checkCenterCycle t (centerCycleWord t) = true := by
  have hmem : t ∈ usableCenterTriples := by
    rcases t with ⟨a, b, c⟩
    simp only [usableCenterTriples, List.bind_eq_flatMap, List.mem_flatMap]
    exact ⟨a, List.mem_finRange a, b, List.mem_finRange b, c, List.mem_finRange c, by simp [ht]⟩
  exact List.all_eq_true.mp centerCycles_check t hmem

/-- The checked reference word retains its length when instantiated at any
two distinct depths and fixes all stickers outside the target orbit. -/
theorem usable_center_cycle_word {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (t : CenterTriple) (ht : usableTriple t = true) :
    ∃ w : List (Move m), w.length = (centerCycleWord t).length ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (cycle t.1 t.2.1 t.2.2 k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  let word := centerCycleWord t
  let p := cycle t.1 t.2.1 t.2.2
  have hc := centerCycleWord_correct t ht
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨_, hon⟩, hoff⟩ := hc
  refine ⟨word.map (mapMove (instantiateDepth d e)), List.length_map _, ?_, ?_⟩
  · intro k
    have hlocal : eval permutation word (speffz 1 2 k) = speffz (m := 2) 1 2 (p k) :=
      Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp hon k (List.mem_finRange k)))
    have hlift := mapSticker_word (instantiateDepth d e) rfl word
      (fun _ _ _ h => instantiateDepth_injective hd he hde h) (speffz 1 2 k)
    rw [hlocal, mapSpeffz, mapSpeffz] at hlift
    exact hlift.symm
  · apply instantiate_fixes_off_orbit hd he hde
    intro s hs
    apply fixes_of_moved_filter_empty _ _ hoff
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hb
    exact hs k (Subtype.ext (beq_iff_eq.mp hk).symm)

/-- Every usable center 3-cycle is realized by a legal slice word that fixes
every sticker outside its specified off-diagonal orbit. -/
theorem usable_center_cycle {m : ℕ} {d e : Fin (m + 1)}
    (hd : d ≠ 0) (he : e ≠ 0) (hde : d ≠ e) (t : CenterTriple) (ht : usableTriple t = true) :
    ∃ w : List (Move m), w.length ≤ 12 ∧
      (∀ k : Fin 24, eval permutation w (speffz d e k) =
        speffz d e (cycle t.1 t.2.1 t.2.2 k)) ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation w s = s := by
  have h := centerCycleWord_correct t ht
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨w, hl, ha, hf⟩ := usable_center_cycle_word hd he hde t ht
  exact ⟨w, hl.le.trans h.1.1, ha, hf⟩

end Rubik.Cube
