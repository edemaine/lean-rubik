module

public import Rubik.FlatFourChoiceActions
import all Rubik.FlatFourChoiceBudget
import Rubik.PackedDigits
import Mathlib.Tactic

/-! Twenty-one passes with two choices per row and a common strip partition. Joint
covering depends on how many successful routes agree on a subset of the passes. -/

@[expose] public section

namespace Rubik.Flat.JointRouting

open FourChoice (localFirst)

/-- A row conjugation for each of the two choices, and a fixed row turn
after the pass. All passes turn the low column. -/
structure Pass where
  lowChoice : Fin 4
  highChoice : Fin 4
  after : Fin 4

/-- The common strip parity determines which 21-pass schedule is used. -/
def schedule (parity : Bool) : List Pass :=
  if parity then
    [⟨0, 1, 3⟩, ⟨2, 3, 3⟩, ⟨3, 2, 2⟩, ⟨1, 3, 0⟩, ⟨3, 2, 2⟩,
     ⟨1, 3, 1⟩, ⟨0, 2, 2⟩, ⟨3, 1, 3⟩, ⟨3, 2, 1⟩, ⟨3, 2, 2⟩,
     ⟨1, 3, 1⟩, ⟨1, 0, 3⟩, ⟨2, 3, 1⟩, ⟨0, 1, 3⟩, ⟨3, 1, 3⟩,
     ⟨0, 2, 0⟩, ⟨1, 3, 1⟩, ⟨1, 3, 0⟩, ⟨3, 2, 3⟩, ⟨3, 1, 2⟩,
     ⟨2, 1, 3⟩]
  else
    [⟨1, 0, 3⟩, ⟨0, 1, 3⟩, ⟨1, 0, 2⟩, ⟨2, 3, 2⟩, ⟨1, 3, 1⟩,
     ⟨2, 3, 2⟩, ⟨0, 2, 3⟩, ⟨3, 2, 2⟩, ⟨1, 0, 3⟩, ⟨1, 3, 2⟩,
     ⟨0, 1, 2⟩, ⟨0, 1, 0⟩, ⟨1, 3, 0⟩, ⟨0, 1, 1⟩, ⟨3, 2, 1⟩,
     ⟨3, 0, 0⟩, ⟨2, 3, 0⟩, ⟨0, 1, 1⟩, ⟨3, 2, 2⟩, ⟨1, 3, 1⟩,
     ⟨3, 1, 1⟩]

def Pass.apply (p : Pass) (parity chooseHigh : Bool) (q : Orbit) : Orbit :=
  let q := localFirst parity (if chooseHigh then p.highChoice else p.lowChoice) q
  let q := if p.after.val.testBit 0 then row false q else q
  if p.after.val.testBit 1 then row true q else q

def run (parity : Bool) (code : Fin 2097152) (q : Orbit) : Orbit :=
  ((schedule parity).zipIdx).foldl (fun q (p, i) => p.apply parity (code.val.testBit i) q) q

open PackedDigits

/-- Tabulate a continuation on the six reachable states. Each branch calls
it on a literal orbit so kernel reduction can share identical subproblems. -/
private def cache {α : Type} (f : Orbit → α) : Orbit → α
  | (false, false, false, false) => f (false, false, false, false)
  | (false, false, true, true) => f (false, false, true, true)
  | (false, true, false, true) => f (false, true, false, true)
  | (true, false, true, false) => f (true, false, true, false)
  | (true, true, false, false) => f (true, true, false, false)
  | (true, true, true, true) => f (true, true, true, true)
  | x => f x

private def join (n a b : ℕ) := a + (b <<< (46 * 2 ^ n))

/-- One 46-bit field per subset of passes. Count both routes from the
given pair of states. In the low half the first choices are independent.
In the high half they must agree and receive twice the weight. -/
private def moments (p : Bool) : List Pass → Orbit → Orbit → ℕ
  | [] => fun x y => if x == solved && y == solved then 1 else 0
  | i :: l => cache fun x => cache fun y =>
    let t := moments p l
    let f := i.apply p false
    let g := i.apply p true
    let same := t (f x) (f y) + t (g x) (g y)
    join l.length (same + (t (f x) (g y) + t (g x) (f y))) (2 * same)

/-- With k shared passes the largest allowed integer count is the
floor of c times the k-th power of the rate. Divide before packing to
keep intermediate powers of the denominator out of the fields. -/
private def caps (c : ℕ) : ℕ → ℕ → ℕ
  | 0, k => c * 278822 ^ k / 256019 ^ k
  | n + 1, k => join n (caps c n k) (caps c n (k + 1))

/-- The low field has no shared passes, so it is the square of the number
of successful routes. Compare all other fields to that baseline times
(278822/256019)^k, reserving the top bit of each field for the comparison. -/
private def check (p : Bool) (q : Orbit) : Bool :=
  let t := moments p (schedule p) q q
  let c := t % 2 ^ 46
  0 < c && compareFields 45 2097152 (caps c 21 0) t ==
    Network.spreadRows 46 2097152 (2 ^ 45)

attribute [local instance] Fintype.decidableForallFintype

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem check_valid : ∀ (p : Bool) (q : Orbit), valid q = true → check p q = true := by
  intro p ⟨b, q⟩
  revert q
  cases p <;> cases b <;> decide +kernel

open Finset
open Conjugated (parity)

def stepAt (p : Bool) (k : ℕ) : Pass :=
  ((schedule p)[k]?).getD ⟨0, 0, 0⟩

private theorem schedule_steps (p : Bool) :
    (schedule p).zipIdx = (List.range 21).map (fun k => (stepAt p k, k)) := by
  cases p <;> rfl

noncomputable def phaseWord {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 2097152) : Sparse.Word m :=
  let pass (i : Fin m) := stepAt (parity (i.val / w)) k
  let hit (i j : Fin m) :=
    if (codes i j).val.testBit k then (pass i).highChoice else (pass i).lowChoice
  let rows (b : ℕ) := univ.filter fun i => (pass i).after.val.testBit b
  FourChoice.phase hit w ++ rowWord false (rows 0) ++ rowWord true (rows 1)

theorem execute_phaseWord {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (phaseWord w k codes) q i j =
      (stepAt (parity (i.val / w)) k).apply (parity (i.val / w)) ((codes i j).val.testBit k) (q i j) := by
  simp [phaseWord, Pass.apply, FourChoice.execute_phase]

noncomputable def routeWord {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 2097152) : Sparse.Word m :=
  (List.range 21).flatMap fun k => phaseWord w k codes

/-- Every column follows the jointly selected route using actual board moves. -/
theorem execute_routeWord {m : ℕ} (w : ℕ) (codes : Fin m → Fin m → Fin 2097152)
    (q : Board (Fin m) (Fin m)) (i j : Fin m) :
    execute (routeWord w codes) q i j =
      run (parity (i.val / w)) (codes i j) (q i j) := by
  let p := parity (i.val / w)
  suffices ∀ (l : List ℕ) (q : Board (Fin m) (Fin m)),
      execute (l.flatMap fun k => phaseWord w k codes) q i j =
        l.foldl (fun q k => (stepAt p k).apply p ((codes i j).val.testBit k) q) (q i j) by
    simpa [routeWord, run, schedule_steps, List.foldl_map, p] using this (List.range 21) q
  intro l q
  induction l generalizing q with
  | nil => rfl
  | cons k l ih =>
    simp only [List.flatMap_cons, execute_append, ih, execute_phaseWord, List.foldl_cons, p]

open RectangleStage (stripRows stripRows_card_le)

def symbols {m : ℕ} (w k : ℕ) (codes : Fin m → Fin m → Fin 2097152) (i j : Fin m) : Fin 4 :=
  let pass := stepAt (parity (i.val / w)) k
  if (codes i j).val.testBit k then pass.highChoice else pass.lowChoice

/-- The number of distinct column patterns controls the row-turn overhead.
There is one column turn per column in each strip and pass. -/
theorem routeWord_length {m : ℕ} (w L : ℕ) (hw : 0 < w)
    (codes : Fin m → Fin m → Fin 2097152)
    (h : ∀ k < 21, ∀ t, ((univ : Finset (Fin m)).image
      (FourChoice.columnPattern (symbols w k codes) (stripRows m w t))).card ≤ L) :
    (routeWord w codes).length ≤ 21 * ((m / w + 2) * (m + 4 * w * L) + 2 * m) := by
  have phaseBound (k : ℕ) (hk : k < 21) :
      (phaseWord w k codes).length ≤ (m / w + 2) * (m + 4 * w * L) + 2 * m := by
    have hstrip (t : ℕ) : (FourChoice.presentPass (symbols w k codes) (stripRows m w t)).length ≤
        m + 4 * w * L := by
      apply (FourChoice.pass_length _ _).trans
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (stripRows_card_le m w t hw)) (h k hk t)) _
    have hpass :
        (FourChoice.phase (symbols w k codes) w).length ≤ (m / w + 2) * (m + 4 * w * L) := by
      rw [FourChoice.phase, FourChoice.passPrefix, List.length_flatMap]
      have hp := List.sum_le_length_nsmul ((List.range (Sparse.oddStripCount m w)).map fun t =>
          (FourChoice.presentPass (symbols w k codes) (stripRows m w t)).length)
        (m + 4 * w * L) (by
          intro a ha
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
          exact hstrip t)
      simp only [List.length_map, List.length_range, nsmul_eq_mul] at hp
      exact hp.trans (Nat.mul_le_mul_right _ (Sparse.oddStripCount_bounds m w).2)
    let rows (b : ℕ) : Finset (Fin m) :=
      univ.filter fun i => (stepAt (parity (i.val / w)) k).after.val.testBit b
    have hr (b : ℕ) : (rows b).card ≤ m := by
      simpa using card_le_univ (rows b)
    change (FourChoice.phase (symbols w k codes) w ++
      (rowWord (J := Fin m) false (rows 0)) ++ rowWord true (rows 1)).length ≤ _
    simp only [rowWord, List.length_append, List.length_map, length_toList]
    have h₀ := hr 0
    have h₁ := hr 1
    omega
  rw [routeWord, List.length_flatMap]
  have hp := List.sum_le_length_nsmul ((List.range 21).map fun k => (phaseWord w k codes).length) _ (by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact phaseBound k (List.mem_range.mp hk))
  simp only [List.length_map, List.length_range, nsmul_eq_mul, Nat.cast_id] at hp
  exact hp

set_option maxRecDepth 16384 in
/-- A width of 39864/4907 times the logarithmic pattern budget leaves strict
slack in the local overlap rate. -/
theorem overlap_rate_width : (278822 : ℕ) ^ 39864 < 2 ^ 4907 * 256019 ^ 39864 := by
  decide +kernel

end Rubik.Flat.JointRouting
