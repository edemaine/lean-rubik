module

public import Rubik.OddHTMProjectedTriples
public import Rubik.OddHTMSuperflipNormalize
public import Rubik.OddHTMSuperflipPrefixData
import Mathlib.Tactic

/-! Replay the recorded pruning decisions for a fixed first turn. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

open WordCertificate

def axisAt (a : Fin 3) : Axis := (![Axis.x, .y, .z] : Fin 3 → Axis) a

abbrev Board := Vector (Fin 24) 12

def advance (t : Fin 18) (b : Board) : Board := b.map (packedEdgeAt t)

def boardOf (p : List (Fin 18)) : Board :=
  Vector.ofFn fun i => applyEdgeWord p (markerEquiv (i,0))

def prefixWeight (a : Fin 3) (b : Board) : Nat :=
  ∑ i : EdgeIndex, frameValue (axisAt a) i (markerEquiv.symm b[i.val])

def tripleLabels (g : Fin 4) (i : Fin 8) : EdgeIndex × EdgeIndex × EdgeIndex :=
  let row := selectedTriples[g.val][i.val]
  have h : row.1 < row.2.1 ∧ row.2.1 < row.2.2 ∧ row.2.2 < 12 := selectedTriples_valid g i
  (⟨row.1, by omega⟩, ⟨row.2.1, by omega⟩, ⟨row.2.2, by omega⟩)

def projection (g : Fin 4) (i : Fin 8) (b : Board) : Option Triple :=
  let labels := tripleLabels g i
  let x := b[labels.1.val]
  let y := b[labels.2.1.val]
  let z := b[labels.2.2.val]
  if h : DistinctTriple x y z then some (Triple.sorted x y z h) else none

def pruningHint (hints depth code : Nat) : Nat :=
  (hints >>> (6 * ((18 ^ depth - 1) / 17 + code))) % 64

def weightHint (hint : Nat) : Bool := decide (1 ≤ hint ∧ hint ≤ 3)

def weightCheck (b : Board) (remaining : Fin 160) (hint : Nat) : Bool :=
  let axis := Fin.ofNat 3 (hint - 1)
  decide (prefixWeight axis b + 4 * budgetCount remaining axis.castSucc < 12)

def projectionCheck (b : Board) (remaining : Fin 160) (hint : Nat) : Bool :=
  if 4 ≤ hint ∧ hint < 36 then
    let group := (Fin.ofNat 4 ((hint - 4) / 8))
    let row := (Fin.ofNat 8 (hint - 4))
    match projection group row b with
    | some s => !(storedPacket group remaining).testBit (RouteWidth * row.val + s.rank)
    | none => false
  else false

def allowed (last t : Fin 18) (remaining : Fin 160) : Bool :=
  decide (0 < budgetCount remaining (turnType t) ∧ (turnAt last).1 ≠ (turnAt t).1)

def replay (hints : Nat) :
    Nat → Nat → Nat → Board → Fin 18 → Fin 160 → Bool
  | 0, depth, code, b, _, remaining =>
    let hint := pruningHint hints depth code
    if weightHint hint then weightCheck b remaining hint else projectionCheck b remaining hint
  | n + 1, depth, code, b, last, remaining =>
    let hint := pruningHint hints depth code
    if weightHint hint then weightCheck b remaining hint else
    if 4 ≤ hint ∧ budgetSize remaining ≤ 7 then projectionCheck b remaining hint else
      (List.finRange 18).all fun t =>
        if allowed last t remaining then
          replay hints n (depth + 1) (18 * code + t.val) (advance t b) t
            (previousBudget remaining (turnType t))
        else true

def startingBudget (half : Fin 2) : Fin 160 :=
  ⟨78 + 80 * half.val, by have := half.isLt; omega⟩

def checkSecond (half : Fin 2) (t₁ t₂ : Fin 18) : Bool :=
  let b₀ := startingBudget half
  if allowed 0 t₁ b₀ then
    let b₁ := previousBudget b₀ (turnType t₁)
    if allowed t₁ t₂ b₁ then
      let board := advance t₂ (advance t₁ (boardOf [0]))
      let row := Fin.ofNat 324 (18 * t₁.val + t₂.val)
      replay prefixHints[half.val][row.val] (2 + half.val) 0 0 board t₂
        (previousBudget b₁ (turnType t₂))
    else true
  else true

end Rubik.Cube.Odd.HTM.EdgeEleven
