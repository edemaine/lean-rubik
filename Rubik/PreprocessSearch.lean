module

public import Rubik.PreprocessReference
public import Rubik.SortedCenterPlan
import Mathlib.Tactic

/-! An executable bounded reference search for exceptional preprocessing,
driven by the sticker colors of the input cube. -/

@[expose] public section

namespace Rubik.Cube

attribute [local instance] Fintype.decidableForallFintype

def referenceTurns : List (Move 1) := do
  let a ← [Axis.x, .y, .z]
  let d ← List.finRange 2
  let b ← [false, true]
  let angle ← [Angle.positive, .half, .negative]
  return (a, (d,b), angle)

theorem mem_referenceTurns (t : Move 1) : t ∈ referenceTurns := by
  rcases t with ⟨a, ⟨d,b⟩, angle⟩
  exact List.mem_flatMap.mpr ⟨a, by cases a <;> simp, List.mem_flatMap.mpr
    ⟨d, List.mem_finRange d, List.mem_flatMap.mpr
      ⟨b, by cases b <;> simp, List.mem_flatMap.mpr ⟨angle, by cases angle <;> simp, by simp⟩⟩⟩⟩

def referenceWords : ℕ → List (List (Move 1))
  | 0 => [[]]
  | n + 1 => [] :: referenceTurns.flatMap fun t => (referenceWords n).map (t :: ·)

theorem mem_referenceWords (w : List (Move 1)) (n : ℕ) :
    w ∈ referenceWords n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [referenceWords]
  | succ n ih =>
    cases w with
    | nil => simp [referenceWords]
    | cons t v =>
      simp [referenceWords, mem_referenceTurns, ih]

def referenceCheck (p : Equiv.Perm (Sticker 1)) (q : State 1) (w : List (Move 1)) : Bool :=
  let g := eval (projectMove 0) w
  let r := eval permutation w * p
  decide (∀ s : Sticker 1, g s = s ∧ q (r.symm s) = solved s)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
theorem referenceCheck_iff (p : Equiv.Perm (Sticker 1)) (q : State 1) (w : List (Move 1)) :
    referenceCheck p q w = true ↔ refPrepCheck p q w := by
  change decide (∀ s : Sticker 1, eval (projectMove 0) w s = s ∧
    q ((eval permutation w * p).symm s) = solved s) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨Equiv.ext (fun s => (h s).1), funext fun s => (h s).2⟩
  · rintro ⟨h₁,h₂⟩ s
    exact ⟨by rw [h₁]; rfl, congrFun h₂ s⟩

def referenceFind (candidates : List (List (Move 1))) (p : Equiv.Perm (Sticker 1)) (q : State 1) :
    Option (List (Move 1)) := candidates.find? (referenceCheck p q)

def referencePrefix {m : ℕ} (candidates : List (List (Move 1))) (q : State m) : Option (List (Move 1)) :=
  candidates.find? fun pre =>
    pre.all (fun t => t.2.1.1 == 0) &&
      (List.finRange m).all (fun i => (referenceFind candidates (eval permutation pre) (refColors i.succ q)).isSome)

theorem referencePrefix_exists {m bound : ℕ} (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) :
    (referencePrefix (referenceWords bound) (execute scramble solved)).isSome := by
  obtain ⟨pre, blocks, hpre, hout, hlen, hsol⟩ := referencePreprocess_exists scramble
  apply List.find?_isSome.mpr
  refine ⟨pre, (mem_referenceWords _ _).mpr (hpre.trans hb), Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
  · exact List.all_eq_true.mpr (fun t ht => beq_iff_eq.mpr (hout t ht))
  · apply List.all_eq_true.mpr
    intro i _
    exact List.find?_isSome.mpr ⟨blocks i, (mem_referenceWords _ _).mpr ((hlen i).trans hb),
      (referenceCheck_iff _ _ _).mpr (hsol i)⟩

/-- This search reads the input colors through the fixed reference projections.
The search bound is independent of the side length. -/
def preprocessColors {m : ℕ} (bound : ℕ) (q : State m) : Option (List (Move m)) := do
  let candidates := referenceWords bound
  let pre ← referencePrefix candidates q
  let p := eval permutation pre
  return localPreprocess (depthWord 0 pre)
    (fun i => depthWord i.succ ((referenceFind candidates p (refColors i.succ q)).getD []))


theorem depthWord_scope {m : ℕ} (d : Fin (m + 1)) (w : List (Move 1)) (t : Move m)
    (ht : t ∈ depthWord d w) : t.2.1.1 = 0 ∨ t.2.1.1 = d := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
  change untagDepth d v.2.1.1 = 0 ∨ untagDepth d v.2.1.1 = d
  generalize v.2.1.1 = a
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
theorem preprocessColors_correct {m bound : ℕ} (hb : exceptionalConstant ≤ bound)
    (scramble : List (Move m)) :
    ∃ word, preprocessColors bound (execute scramble solved) = some word ∧
      word.length ≤ bound * (m + 1) ∧
      ∀ (i : Fin m) (s : Sticker m), OneDepth i.succ s →
        execute word (execute scramble solved) s = solved s := by
  let q := execute scramble solved
  let candidates := referenceWords bound
  have hn := referencePrefix_exists hb scramble
  cases h : referencePrefix candidates q with
  | none => change (referencePrefix candidates q).isSome = true at hn; simp [h] at hn
  | some pre =>
    have hfound := List.find?_some h
    simp only [Bool.and_eq_true_iff] at hfound
    have hout (t : Move 1) (ht : t ∈ pre) : t.2.1.1 = 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp hfound.1 t ht)
    let find (i : Fin m) := referenceFind candidates (eval permutation pre) (refColors i.succ q)
    let blocks (i : Fin m) := (find i).getD []
    have hbFind (i : Fin m) : find i = some (blocks i) := by
      have hs : (find i).isSome = true := List.all_eq_true.mp hfound.2 i (List.mem_finRange i)
      cases hf : find i with
      | none => simp [hf] at hs
      | some v => simp [blocks, hf]
    have hbl (i : Fin m) : (blocks i).length ≤ bound :=
      (mem_referenceWords _ _).mp (List.mem_of_find?_eq_some (hbFind i))
    have hbCorrect (i : Fin m) :
        refPrepCheck (eval permutation pre) (refColors i.succ q) (blocks i) :=
      (referenceCheck_iff _ _ _).mp (List.find?_some (hbFind i))
    let out := localPreprocess (depthWord 0 pre) (fun i => depthWord i.succ (blocks i))
    refine ⟨out, ?_, ?_, ?_⟩
    · unfold preprocessColors
      change (referencePrefix candidates q >>= fun pre => some (localPreprocess (depthWord 0 pre)
        (fun i => depthWord i.succ ((referenceFind candidates (eval permutation pre) (refColors i.succ q)).getD [])))) = _
      rw [h]
      rfl
    · have hp : pre.length ≤ bound := (mem_referenceWords _ _).mp (List.mem_of_find?_eq_some h)
      have hs : (((List.finRange m).map fun i => (blocks i).length).sum) ≤ m * bound := by
        simpa only [List.length_map, List.length_finRange, Nat.nsmul_eq_mul] using
          List.sum_le_length_nsmul ((List.finRange m).map fun i => (blocks i).length) bound (by
            intro n hn
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
            exact hbl i)
      simp only [out, localPreprocess, List.length_append, List.length_flatMap, depthWord, List.length_map]
      rw [Nat.mul_succ, Nat.mul_comm bound m]
      exact Nat.add_le_add hp hs |>.trans_eq (Nat.add_comm ..)
    · have hc := (refPrepCheck_iff q pre hout blocks).mp hbCorrect
      exact (localPreprocess_correct q (depthWord 0 pre) (fun i => depthWord i.succ (blocks i))
        (fun i => depthWord_scope i.succ (blocks i)) hc.1).mp hc.2


/-- The complete executable even-cube pipeline takes a sticker coloring
as input. The exceptional search uses one size-independent bound. -/
def solveColors {m : ℕ} (bound w : ℕ) (q : State m) : Option (List (Move m)) := do
  let pre ← preprocessColors bound q
  return pre ++ permnet61SortedPlan w (execute pre q)

theorem solveColors_correct {m bound w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (hb : exceptionalConstant ≤ bound) (scramble : List (Move m)) :
    ∃ word, solveColors bound w (execute scramble solved) = some word ∧
      Solves word (execute scramble solved) ∧
      word.length ≤ bound * (m + 1) +
        61 * ((m / w + 1) * (2 * m + (30 + 48 * w) * 2 ^ w)) := by
  obtain ⟨pre, he, hl, hpre⟩ := preprocessColors_correct hb scramble
  let q := execute (scramble ++ pre) solved
  let main := permnet61SortedPlan w q
  have hcat (a b : List (Move m)) (s : State m) : execute (a ++ b) s = execute b (execute a s) :=
    (centerGrid m faceIndex).execute_append a b s
  refine ⟨pre ++ main, ?_, ?_, ?_⟩
  · rw [solveColors, he]
    change some (pre ++ permnet61SortedPlan w (execute pre (execute scramble solved))) = some (pre ++ main)
    rw [← hcat]
  · change execute (pre ++ main) (execute scramble solved) = solved
    rw [hcat, ← hcat scramble pre]
    funext s
    have h := permnet61SortedPlan_correct hw (scramble ++ pre) s
    rcases sticker_covered hm s with ⟨i, hi⟩ | hs
    · exact (h.1 ⟨i, hi⟩).trans ((congrFun (hcat scramble pre solved) s).trans (hpre i s hi))
    · exact h.2 hs
  · rw [List.length_append]
    exact Nat.add_le_add hl (permnet61SortedPlan_length (w := w) q)

end Rubik.Cube
