module

public import Rubik.OddHTMCornerTwelveGeometry

/-! Check the coverage of eleven-turn corner solutions in blocks of 72 permutation rows.
A routed setup contributes an entire bitmap. The remaining points carry individual setups. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Eleven

open Checks Network ShortSetup WordCertificate

structure RoutedSetup where
  alternative : Alternative
  routing : List BitRouteStage

structure Plan where
  baseline : List (Fin 18)
  routed : List RoutedSetup
  individual : Array Alternative
  points : Vector (List Nat) 70

def permutationAfter (p : Fin 5040) (w : List (Fin 9)) : Fin 5040 :=
  (shift (p, 0) w).1

def twistAfter (q : Fin 729) (w : List (Fin 9)) : Fin 729 :=
  (shift (0, q) w).2

theorem shift_components (k : DenseKey) (w : List (Fin 9)) :
    shift k w = (permutationAfter k.1 w, twistAfter k.2 w) := by
  induction w generalizing k with
  | nil => rfl
  | cons t w ih =>
    unfold permutationAfter twistAfter
    change fastStep t (shift k w) =
      ((fastStep t (shift (k.1, 0) w)).1, (fastStep t (shift (0, k.2) w)).2)
    rw [ih k, ih (k.1, 0), ih (0, k.2)]
    rfl

def checkRoute (r : RoutedSetup) : Bool :=
  r.routing.all (fun s => s.valid && decide ((s.lower <<< s.distance) < 2 ^ 1024)) &&
    (List.finRange 729).all fun q =>
      routeIndex r.routing q.val == (twistAfter q r.alternative.correction).val

def restLayer (alt : Alternative) : RowLayer := cornerLayers[11 - alt.setup.length]'(by omega)

def pulled (b : Fin 70) (r : RoutedSetup) : Nat :=
  let w := r.alternative.correction
  let incoming := packet fun j => rowAt (restLayer r.alternative) (permutationAfter (rowEquiv (b, j)) w)
  applyRowsRoute 1024 72 r.routing incoming

def pointRow (n : Nat) : Fin 72 := Fin.ofNat 72 n

def pointTwist (n : Nat) : Fin 729 := Fin.ofNat 729 (n / 72)

def pointChoice (p : Plan) (n : Nat) : Option Alternative :=
  p.individual[n / (72 * 729)]?

def checkPoint (p : Plan) (b : Fin 70) (n : Nat) : Bool :=
  (pointChoice p n).any fun a =>
    let key := shift (rowEquiv (b, pointRow n), pointTwist n) a.correction
    (rowAt (restLayer a) key.1).testBit key.2.val

def pointMask (xs : List Nat) : Nat :=
  xs.foldl (fun acc n => acc ||| (1 <<< (1024 * (pointRow n).val + (pointTwist n).val))) 0

def checkBlock (p : Plan) (b : Fin 70) : Bool :=
  let points := p.points[b.val]
  points.all (checkPoint p b) &&
    p.routed.foldl (fun acc r => acc ||| pulled b r) (pointMask points) == cornerLayers[11][b.val]

def checkSetup (i : Fin 24) (p : Plan) (a : Alternative) : Bool :=
  decide (a.setup.length ≤ 11) && applyWord a.setup (markerIndex i) == 28 &&
    checkRelative p.baseline a

def checkPlan (i : Fin 24) (p : Plan) : Bool :=
  applyWord p.baseline (markerIndex i) == 28 &&
    p.routed.all (fun r => checkSetup i p r.alternative && checkRoute r) &&
    p.individual.toList.all (checkSetup i p)

end Rubik.Cube.Odd.HTM.CornerAnchor.Eleven
