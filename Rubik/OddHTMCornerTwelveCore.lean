module

public import Rubik.OddHTMCornerTwelveData
public import Rubik.OddHTMWordCertificate
import Mathlib.Tactic

/-! Check the alternate setups using cached anchored-corner transitions. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup

open Checks Network WordCertificate

def marker (i : Fin 24) : CornerSticker := cornerStickers[i.val]'(by
  have h : cornerStickers.length = 24 := rfl
  rw [h]
  exact i.isLt)

theorem marker_surjective : Function.Surjective marker := by
  intro e
  obtain ⟨j, hj, h⟩ := List.getElem_of_mem (mem_cornerStickers e)
  exact ⟨⟨j, by simpa only [show cornerStickers.length = 24 from rfl] using hj⟩, h⟩

def rowBlock (p : Fin 5040) : Fin 70 := ⟨p.val / 72, by have := p.isLt; omega⟩

def rowOffset (p : Fin 5040) : Fin 72 := Fin.ofNat 72 p.val

theorem rowIndex (p : Fin 5040) : rowEquiv (rowBlock p, rowOffset p) = p := by
  apply Fin.ext
  change p.val % 72 + 72 * (p.val / 72) = p.val
  rw [Nat.add_comm]
  exact Nat.div_add_mod _ _

def packedTwist (t : Fin 9) (q : Fin 729) : Fin 729 :=
  Fin.ofNat 729 ((twistCodes[t.val] >>> (10 * q.val)) % 1024)

def fastStep (t : Fin 9) (p : DenseKey) : DenseKey :=
  (predecessor (inverseAnchor t) (rowBlock p.1) (rowOffset p.1), packedTwist t p.2)

def shift (key : DenseKey) (word : List (Fin 9)) : DenseKey :=
  word.foldr fastStep key

def seen (key : DenseKey) : Bool :=
  (rowAt cornerLayers[10] key.1).testBit key.2.val

def checkGeometry (i : Fin 24) : Bool :=
  let p := plans[i.val]
  let valid := fun w : List (Fin 18) =>
    decide (w.length ≤ 2) && (wordCornerAction (w.map turnAt)).onSticker (marker i) == (0, 0)
  valid p.base &&
    p.alternatives.all fun alt =>
      valid alt.setup &&
      (List.finRange 8).all fun k =>
        (wordCornerAction (alt.correction.map anchorTurn)).onSticker (k, 0) ==
          (wordCornerAction (undo inverseTurn (alt.setup.map turnAt) ++
            p.base.map turnAt)).onSticker (k, 0)

def holeMask (b : Fin 70) : Nat :=
  holes[b.val].foldl (fun acc (j, q) => acc ||| 2 ^ (1024 * j.val + q.val)) 0

def checkHoles (b : Fin 70) : Bool :=
  (cornerLayers[10][b.val] ||| holeMask b) == cornerLayers[11][b.val]

def checkAlternatives (i : Fin 24) (b : Fin 70) : Bool :=
  let p := plans[i.val]
  if p.base.length ≤ 1 then true
  else holes[b.val].all fun (j, q) =>
    p.alternatives.any fun alt => seen (shift (rowEquiv (b, j), q) alt.correction)

end Rubik.Cube.Odd.HTM.CornerAnchor.ShortSetup
