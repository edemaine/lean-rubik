module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Logic.Function.Iterate
import Rubik.AbstractBridge

/-!
# Move bounds for large Rubik's cubes

This formal abstract defines a cube using grid coordinates, sticker colors,
and slice turns. It proves the bound with leading coefficient `30.5` for
all sufficiently large cubes, of either parity.

To check what the formalization proves, read the definitions and theorem
statement here. Lean checks the proof through `Rubik.AbstractBridge`,
which connects this model to the even- and odd-cube proofs.
-/

@[expose] public section

namespace Rubik.Abstract

/- A cubie position has three coordinates in `{0, …, n - 1}`. The axes
`x`, `y`, and `z` point right, up, and front. A face specifies its normal
axis and whether it is on the positive side (`true`). -/
abbrev Axis := Fin 3
abbrev x : Axis := 0
abbrev y : Axis := 1
abbrev z : Axis := 2
abbrev Position (n : ℕ) := Axis → Fin n
abbrev Face := Axis × Bool

/-- A slot specifies a cubie and a face. Exterior slots carry the stickers. -/
abbrev Slot (n : ℕ) := Position n × Face

/-- A slot lies on its specified face when its coordinate along the face's
axis is `n - 1` on the positive side or `0` on the negative side. -/
def OnSurface {n : ℕ} (slot : Slot n) : Prop :=
  let (position, (axis, positive)) := slot
  (position axis).val = if positive then n - 1 else 0

/-- A sticker is an exterior slot. Lean's `Subtype` pairs the slot with a
proof that it lies on the specified face. -/
abbrev Sticker (n : ℕ) := Subtype (fun slot : Slot n => OnSurface slot)

/-- A coloring assigns a color to each sticker. The six colors are named
after the faces they occupy on the solved cube. -/
abbrev Coloring (n : ℕ) := Sticker n → Face

/-- In the solved coloring, each sticker has the color of its face. -/
def solved {n : ℕ} : Coloring n := fun sticker =>
  let (_, face) := sticker.val
  face

/-- A slice turn selects an axis, a coordinate along that axis, and an angle.
The angle index `k` represents `k + 1` positive quarter turns. All three
angles cost one move. -/
abbrev Move (n : ℕ) := Axis × Fin n × Fin 3

/-- A positive quarter turn about axis `a` carries the next axis `b`
toward `c`, in cyclic order. It rotates the position and the outward
normal together. The map `Fin.rev` reflects a coordinate about the center. -/
def rotate {n : ℕ} (a : Axis) (s : Slot n) : Slot n :=
  let (p, (d, positive)) := s
  let b := a + 1
  let c := a + 2
  (fun i => if i = a then p a else if i = b then (p c).rev else p b,
    if d = a then (a, positive) else if d = b then (c, positive) else (b, !positive))

/-- A slice quarter turn fixes every slot outside the selected layer. -/
def quarter {n : ℕ} (a : Axis) (layer : Fin n) (s : Slot n) : Slot n :=
  let (position, _) := s
  if position a = layer then rotate a s else s

/-- The source of a sticker after a move is given by the inverse turn. -/
def before {n : ℕ} (move : Move n) (s : Sticker n) : Sticker n :=
  let (a, layer, angle) := move
  ⟨Nat.iterate (quarter a layer) (3 - angle.val) s.val, by
    exact AbstractBridge.iterate_quarter_onSurface a layer _ s.property⟩

/-- Apply a list of moves in order, reading each sticker's color from its
source before the move. -/
def execute {n : ℕ} (moves : List (Move n)) (q : Coloring n) : Coloring n :=
  moves.foldl (fun state move s => state (before move s)) q

/-- A coloring is reachable if a sequence of slice turns takes the solved
cube to it. -/
def Reachable {n : ℕ} (q : Coloring n) : Prop :=
  ∃ scramble : List (Move n), execute scramble solved = q

/-- **Main theorem.** For every positive `ε`, every reachable coloring of
every sufficiently large cube has a solution of length at most
`(30.5 + ε) * n^2 / log₂ n` in the slice-turn metric. -/
theorem large_cube_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : Coloring n, Reachable q →
      ∃ solution : List (Move n), execute solution q = solved ∧
        (solution.length : ℝ) ≤ (30.5 + ε) * (n : ℝ) ^ 2 / Real.logb 2 n :=
  AbstractBridge.large_cube_bound ε hε

end Rubik.Abstract
