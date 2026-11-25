module

public import Rubik.OddHTMCornerAnchorData
public import Rubik.OddHTMCornerAnchorTransitions
import Mathlib.Tactic

/-! Replay the recorded corner transitions on batches of 72 permutation rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.Checks

open Network

def rowEquiv : Fin 70 × Fin 72 ≃ Fin 5040 := finProdFinEquiv

def rowAt (layer : RowLayer) (i : Fin 5040) : Nat :=
  let bits := layer[i.val / 72]'(by have := i.isLt; omega)
  (bits >>> (1024 * (i.val % 72))) % 2 ^ 1024

def packet (f : Fin 72 → Nat) : Nat := packRows 1024 ((List.finRange 72).map f)

def predecessor (t : Fin 9) (b : Fin 70) (j : Fin 72) : Fin 5040 :=
  Fin.ofNat 5040 ((anchorPredecessors[t.val][b.val] >>> (13 * j.val)) % 8192)

def predecessorCheck (t : Fin 9) (b : Fin 70) : Bool :=
  (List.finRange 72).all fun j =>
    (predecessor t b j).val == densePermStep (inverseAnchor t) (rowEquiv (b, j)).val

def routes (t : Fin 9) : List BitRouteStage := anchorTwistRoutes[t.val]

def routeCheck (t : Fin 9) : Bool :=
  (routes t).all (fun s => s.valid && decide ((s.lower <<< s.distance) < 2 ^ 1024)) &&
    (List.finRange 729).all fun q =>
      routeIndex (routes t) q.val == (denseTwistStep (inverseAnchor t) q).val

def pulledRows (layer : RowLayer) (b : Fin 70) (t : Fin 9) : Nat :=
  let data := packet (fun j => rowAt layer (predecessor t b j))
  if data == 0 then 0 else applyRowsRoute 1024 72 (routes t) data

def layerPacket (layer : RowLayer) (b : Fin 70) : Nat :=
  layer[b.val]

def checkedLayer (d : Fin 11) (b : Fin 70) : Bool :=
  let old := cornerLayers[d.val]'(by omega)
  let new := cornerLayers[d.val + 1]'(by omega)
  let reached := (List.finRange 9).foldl (fun acc t => acc ||| pulledRows old b t) (layerPacket old b)
  reached == layerPacket new b

end Rubik.Cube.Odd.HTM.CornerAnchor.Checks
