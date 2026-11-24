module

public import Init.Data.Vector.OfFn

/-! The executable vector codec for the phase-two pull tables. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def rankFactorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * rankFactorial n

def rankImages : (n : Nat) → Vector Nat n → Nat
  | 0, _ => 0
  | n + 1, images =>
    let head := images[0]
    let tail := Vector.ofFn fun i : Fin n =>
      let y := images[i.val + 1]
      (if y == 0 then head else y) - 1
    rankImages n tail + rankFactorial n * head

def unrankImages : (n : Nat) → Nat → Vector Nat n
  | 0, _ => #v[]
  | n + 1, rank =>
    let head := rank / rankFactorial n
    let tail := unrankImages n (rank % rankFactorial n)
    Vector.ofFn (Fin.cases head fun i : Fin n =>
      let y := tail[i.val] + 1
      if y == head then 0 else y)

namespace CosetBitmap

def permutationImages8 : Vector (Vector Nat 8) 40320 :=
  Vector.ofFn fun i => unrankImages 8 i.val

def rankComposedImages (move input : Vector Nat 8) : Nat :=
  rankImages 8 (Vector.ofFn fun j : Fin 8 => move[input[j.val]]!)

def movedRank8 (move : Vector Nat 8) (i : Fin 40320) : Nat :=
  rankComposedImages move permutationImages8[i.val]

def buildRankArray (move : Vector Nat 8) (scale : Nat) : Vector Nat 40320 :=
  Vector.ofFn fun i => movedRank8 move i * scale

end CosetBitmap

end Rubik.Cube.Odd.HTM
