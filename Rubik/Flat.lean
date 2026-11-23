module

public import Rubik.Rectangles
public import Mathlib.Data.Fintype.Prod

/-! The three-stage commutator network for the even flat cube (§3). -/

@[expose] public section

namespace Rubik.Flat

/-- The four visible colors in an orbit, in row-major order. -/
abbrev Orbit := Bool × Bool × Bool × Bool

def color (q : Orbit) : Bool → Bool → Bool
  | false, false => q.1
  | false, true => q.2.1
  | true, false => q.2.2.1
  | true, true => q.2.2.2

def ofColor (f : Bool → Bool → Bool) : Orbit :=
  (f false false, f false true, f true false, f true true)

def solved : Orbit := (false, false, false, false)

/-- Turning a row reverses its columns and exposes the back of each sticker pair. -/
def row (side : Bool) (q : Orbit) : Orbit :=
  ofColor fun i j => if i = side then !color q i (!j) else color q i j

/-- Turning a column reverses its rows and exposes the back of each sticker pair. -/
def col (side : Bool) (q : Orbit) : Orbit :=
  ofColor fun i j => if j = side then !color q (!i) j else color q i j

/-- A half turn in the plane of the board gives both reflections without flipping colors. -/
def face (q : Orbit) : Orbit :=
  ofColor fun i j => color q (!i) (!j)

def valid (q : Orbit) : Bool :=
  q == (false, false, false, false) ||
  q == (false, false, true, true) ||
  q == (false, true, false, true) ||
  q == (true, false, true, false) ||
  q == (true, true, false, false) ||
  q == (true, true, true, true)

attribute [local instance] Fintype.decidableForallFintype

theorem row_valid : ∀ (side : Bool) (q : Orbit), valid q = true → valid (row side q) = true := by
  decide

theorem col_valid : ∀ (side : Bool) (q : Orbit), valid q = true → valid (col side q) = true := by
  decide

theorem face_valid : ∀ q : Orbit, valid q = true → valid (face q) = true := by
  decide

@[simp] theorem row_row : ∀ (side : Bool) (q : Orbit), row side (row side q) = q := by
  decide

@[simp] theorem col_col : ∀ (side : Bool) (q : Orbit), col side (col side q) = q := by
  decide

/-- The three stages are presented in execution order, as in §3.4. -/
def stage : Fin 3 → Orbit → Orbit
  | 0, q => col true (row false (col true (row false q)))
  | 1, q => row false (col true (row false (col true q)))
  | 2, q => row false (col false (row false (col false q)))

/-- The decision to apply each stage is determined from the input orbit. -/
def flags (q : Orbit) : Bool × Bool × Bool :=
  match q with
  | (false, false, true, true) => (false, true, true)
  | (false, true, false, true) => (false, true, false)
  | (true, false, true, false) => (false, false, true)
  | (true, true, false, false) => (true, false, false)
  | (true, true, true, true) => (true, false, true)
  | _ => (false, false, false)

def selected (s : Fin 3) (q : Orbit) : Bool :=
  match s with
  | 0 => (flags q).1
  | 1 => (flags q).2.1
  | 2 => (flags q).2.2

def optional (s : Fin 3) (bit : Bool) (q : Orbit) : Orbit :=
  if bit then stage s q else q

theorem stages_solve : ∀ q : Orbit, valid q = true →
    optional 2 (selected 2 q) (optional 1 (selected 1 q) (optional 0 (selected 0 q) q))
      = solved := by
  decide

/-- An even rectangular board has a pair of reflected coordinates for each row
and column index. A square flat cube uses the same index type for both. -/
abbrev Board (I J : Type*) := I → J → Orbit

inductive Move (I J : Type*) where
  | row (i : I) (side : Bool)
  | col (j : J) (side : Bool)
  | face

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

def applyMove (turn : Move I J) (q : Board I J) : Board I J :=
  match turn with
  | .row r side => fun i j => if i = r then row side (q i j) else q i j
  | .col c side => fun i j => if j = c then col side (q i j) else q i j
  | .face => fun i j => face (q i j)

def execute (word : List (Move I J)) (q : Board I J) : Board I J :=
  word.foldl (fun board move => applyMove move board) q

@[simp] theorem execute_append (u v : List (Move I J)) (q : Board I J) :
    execute (u ++ v) q = execute v (execute u q) := List.foldl_append

theorem execute_valid (word : List (Move I J)) (q : Board I J)
    (h : ∀ i j, valid (q i j) = true) : ∀ i j, valid (execute word q i j) = true := by
  induction word generalizing q with
  | nil => exact h
  | cons turn word ih =>
    apply ih
    intro i j
    cases turn with
    | row r side =>
      by_cases hr : i = r <;> simp [applyMove, hr, h, row_valid]
    | col c side =>
      by_cases hc : j = c <;> simp [applyMove, hc, h, col_valid]
    | face => exact face_valid _ (h i j)

noncomputable def rowWord (side : Bool) (rows : Finset I) : List (Move I J) :=
  rows.toList.map (fun i => .row i side)

noncomputable def colWord (side : Bool) (cols : Finset J) : List (Move I J) :=
  cols.toList.map (fun j => .col j side)

private theorem execute_row_list (side : Bool) (rows : List I) (hn : rows.Nodup)
    (q : Board I J) (i : I) (j : J) :
    execute (rows.map (fun r => .row r side)) q i j =
      if i ∈ rows then row side (q i j) else q i j := by
  induction rows generalizing q with
  | nil => simp [execute]
  | cons r rows ih =>
    rw [List.nodup_cons] at hn
    change execute (rows.map (fun r => .row r side)) (applyMove (.row r side) q) i j = _
    rw [ih hn.2]
    by_cases hr : i = r
    · subst r
      simp [applyMove, hn.1]
    · simp [applyMove, hr]

private theorem execute_col_list (side : Bool) (cols : List J) (hn : cols.Nodup)
    (q : Board I J) (i : I) (j : J) :
    execute (cols.map (fun c => .col c side)) q i j =
      if j ∈ cols then col side (q i j) else q i j := by
  induction cols generalizing q with
  | nil => simp [execute]
  | cons c cols ih =>
    rw [List.nodup_cons] at hn
    change execute (cols.map (fun c => .col c side)) (applyMove (.col c side) q) i j = _
    rw [ih hn.2]
    by_cases hc : j = c
    · subst c
      simp [applyMove, hn.1]
    · simp [applyMove, hc]

@[simp] theorem execute_rowWord (side : Bool) (rows : Finset I) (q : Board I J)
    (i : I) (j : J) :
    execute (rowWord side rows) q i j = if i ∈ rows then row side (q i j) else q i j := by
  simpa [rowWord] using execute_row_list side rows.toList rows.nodup_toList q i j

@[simp] theorem execute_colWord (side : Bool) (cols : Finset J) (q : Board I J)
    (i : I) (j : J) :
    execute (colWord side cols) q i j = if j ∈ cols then col side (q i j) else q i j := by
  simpa [colWord] using execute_col_list side cols.toList cols.nodup_toList q i j

noncomputable def rectangleWord (s : Fin 3) (rows : Finset I) (cols : Finset J) : List (Move I J) :=
  let h := rowWord false rows
  let v₁ := colWord false cols
  let v₂ := colWord true cols
  match s with
  | 0 => h ++ v₂ ++ h ++ v₂
  | 1 => v₂ ++ h ++ v₂ ++ h
  | 2 => v₁ ++ h ++ v₁ ++ h

omit [DecidableEq I] [DecidableEq J] in
theorem rectangleWord_length (s : Fin 3) (rows : Finset I) (cols : Finset J) :
    (rectangleWord s rows cols).length = 2 * rows.card + 2 * cols.card := by
  rcases s with ⟨s, hs⟩
  have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases h with rfl | rfl | rfl <;> simp [rectangleWord, rowWord, colWord] <;> omega

theorem execute_rectangleWord (s : Fin 3) (rows : Finset I) (cols : Finset J)
    (q : Board I J) (i : I) (j : J) :
    execute (rectangleWord s rows cols) q i j =
      if i ∈ rows ∧ j ∈ cols then stage s (q i j) else q i j := by
  rcases s with ⟨s, hs⟩
  have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases h with rfl | rfl | rfl <;>
    by_cases hi : i ∈ rows <;> by_cases hj : j ∈ cols <;>
    simp [rectangleWord, stage, hi, hj]

end Rubik.Flat
