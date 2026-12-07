module

public import Rubik.FlatTernaryOddMoveSound
import all Rubik.FlatOdd
import Mathlib.Tactic

/-! Express the odd board's adjusted interior as a local lookup on the
raw orbit, its four cross flags, and the wide-strip parity. -/

@[expose] public section

namespace Rubik.Flat.Odd

open Finset Ternary

def crossRowFlag {m : ℕ} (q : State m) (i : Fin m) (s : Bool) : Bool := q (some (i, s)) none

def crossColFlag {m : ℕ} (q : State m) (j : Fin m) (s : Bool) : Bool :=
  if q none none then !(q none (some (j, !s))) else q none (some (j, s))

def applyRows (o : Orbit) (r : Bool → Bool) : Orbit :=
  ofColor fun a b => if r a then !color o a (!b) else color o a b

def applyCols (o : Orbit) (c : Bool → Bool) : Orbit :=
  ofColor fun a b => if c b then !color o (!a) b else color o a b

def adjustOrbit (o : Orbit) (r c : Bool → Bool) (shift : Bool) : Orbit :=
  let v := applyCols (applyRows o r) c
  col true (if shift then row false v else v)

private theorem crossPrep_orbit {m : ℕ} (q : State m) (i j : Fin m) :
    inner (execute (crossPrep q) q) i j =
      applyCols (applyRows (inner q i j) (crossRowFlag q i)) (crossColFlag q j) := by
  let pivot : List (Move m) := if q none none then [.row none] else []
  let p := execute pivot q
  let rows := (univ : Finset (Fin m × Bool)).filter fun a => p (some a) none = true
  let cols := (univ : Finset (Fin m × Bool)).filter fun a => p none (some a) = true
  let rs := rows.toList.map (fun a => (some a : Coord m))
  let cs := cols.toList.map (fun a => (some a : Coord m))
  have hc : crossPrep q = pivot ++ rs.map Move.row ++ cs.map Move.col := by
    simp [crossPrep, pivot, p, rs, cs, rows, cols, List.map_map, Function.comp_def]
  have hpRow (a : Coord m) (s : Bool) : p (some (i, s)) a = q (some (i, s)) a := by
    cases h : q none none <;> simp [p, pivot, h, execute, applyMove]
  have hpCol (s : Bool) : p none (some (j, s)) = crossColFlag q j s := by
    cases h : q none none <;> simp [p, pivot, h, execute, applyMove, crossColFlag, reflect]
  have hr (s : Bool) : some (i, s) ∈ rs ↔ crossRowFlag q i s = true := by
    simp [rs, rows, crossRowFlag, hpRow]
  have ht (s : Bool) : some (j, s) ∈ cs ↔ crossColFlag q j s = true := by
    simp [cs, cols, hpCol]
  have hrs : rs.Nodup := rows.nodup_toList.map (Option.some_injective _)
  have hcs : cs.Nodup := cols.nodup_toList.map (Option.some_injective _)
  rw [hc, execute_append, execute_append]
  have hpoint (a b : Bool) :
      execute (cs.map Move.col) (execute (rs.map Move.row) p) (some (i, a)) (some (j, b)) =
        if crossColFlag q j b then
          !(if crossRowFlag q i (!a) then !(q (some (i, !a)) (some (j, !b))) else q (some (i, !a)) (some (j, b)))
        else if crossRowFlag q i a then !(q (some (i, a)) (some (j, !b))) else q (some (i, a)) (some (j, b)) := by
    simp only [run_cols _ hcs, reflect, run_rows _ hrs, hr, ht, hpRow]
  simp only [inner, applyCols, applyRows, ofColor]
  simp [← show p = execute pivot q from rfl, hpoint, color]

theorem ternaryInput_orbit {m : ℕ} (q : State m) (u : ℕ) (i j : Fin m) :
    ternaryInput q u i j =
      adjustOrbit (inner q i j) (crossRowFlag q i) (crossColFlag q j)
        (Conjugated.parity (i.val / wide u)) := by
  unfold ternaryInput ternaryShift adjustOrbit
  rw [execute_lift]
  simp only [Flat.execute_append, execute_rowWord, execute_colWord, oddRows, mem_univ, mem_filter, true_and,
    ite_true, crossPrep_orbit]

end Rubik.Flat.Odd
