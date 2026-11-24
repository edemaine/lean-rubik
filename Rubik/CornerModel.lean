module

public import Rubik.ExceptionalBound
public meta import Rubik.ExceptionalBound
import Mathlib.Tactic

/-! A 24-wire model of the corner stickers, including their oriented triples. -/

@[expose] public section

namespace Rubik.Cube

def cornerWire (i : Fin 24) : Sticker 0 :=
  let x := (i.val / 3).testBit 2
  let y := (i.val / 3).testBit 1
  let z := (i.val / 3).testBit 0
  let a : Axis := if i.val % 3 = 0 then .y
    else if decide (i.val % 3 = 1) ^^ x ^^ y ^^ z then .x else .z
  let p : Position 0 := ((0, x), (0, y), (0, z))
  ⟨(p, (a, (coordinate a p).2)), by cases a <;> rfl⟩

def cornerIndex (s : Sticker 0) : Fin 24 :=
  ((List.finRange 24).find? fun i => (cornerWire i).val == s.val).getD 0

theorem cornerIndex_wire (i : Fin 24) : cornerIndex (cornerWire i) = i := by
  fin_cases i <;> decide +kernel

theorem cornerWire_index (s : Sticker 0) : cornerWire (cornerIndex s) = s := by
  rcases s with ⟨⟨⟨⟨dx, x⟩, ⟨dy, y⟩, ⟨dz, z⟩⟩, a, side⟩, hs⟩
  have hx : dx = 0 := Fin.ext (Nat.lt_one_iff.mp dx.isLt)
  have hy : dy = 0 := Fin.ext (Nat.lt_one_iff.mp dy.isLt)
  have hz : dz = 0 := Fin.ext (Nat.lt_one_iff.mp dz.isLt)
  subst dx dy dz
  change coordinate a ((0, x), (0, y), (0, z)) = (0, side) at hs
  cases a <;> cases x <;> cases y <;> cases z <;> cases side <;> cases hs <;> decide +kernel

def cornerWires : Fin 24 ≃ Sticker 0 where
  toFun := cornerWire
  invFun := cornerIndex
  left_inv := cornerIndex_wire
  right_inv := cornerWire_index

def cornerTurn (t : Move 0) : Equiv.Perm (Fin 24) :=
  cornerWires.trans ((permutation t).trans cornerWires.symm)

theorem cornerTurn_action (t : Move 0) (i : Fin 24) :
    cornerWires (cornerTurn t i) = permutation t (cornerWires i) := by
  change cornerWires (cornerWires.symm (permutation t (cornerWires i))) = _
  rw [Equiv.apply_symm_apply]

theorem eval_cornerTurn (w : List (Move 0)) (i : Fin 24) :
    cornerWires (eval cornerTurn w i) = eval permutation w (cornerWires i) := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    rw [eval_cons, eval_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, cornerTurn_action]

def cornerPeer (i : Fin 24) : Fin 24 :=
  ⟨3 * (i.val / 3) + (i.val % 3 + 1) % 3, by have := i.isLt; omega⟩

def cornerMarkers : List (Fin 24) :=
  (List.finRange 24).filter fun i => i.val % 3 == 0

theorem cornerMarkers_mem (i : Fin 24) : i ∈ cornerMarkers ↔ i.val % 3 = 0 := by
  simp [cornerMarkers, List.mem_filter]

theorem cornerMarkers_nodup : cornerMarkers.Nodup :=
  (List.nodup_finRange 24).filter _

set_option maxRecDepth 8192 in
theorem cornerPeer_turn (t : Move 0) (i : Fin 24) :
    cornerTurn t (cornerPeer i) = cornerPeer (cornerTurn t i) := by
  have h (v : Move 0) : (List.finRange 24).all (fun k =>
      cornerTurn v (cornerPeer k) == cornerPeer (cornerTurn v k)) = true := by
    rcases v with ⟨a, ⟨d, side⟩, angle⟩
    have hd : d = 0 := Fin.ext (Nat.lt_one_iff.mp d.isLt)
    subst d
    cases a <;> cases side <;> cases angle <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (h t) i (List.mem_finRange i))

theorem cornerPeer_word (w : List (Move 0)) (i : Fin 24) :
    eval cornerTurn w (cornerPeer i) = cornerPeer (eval cornerTurn w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    simp only [eval_cons, Equiv.Perm.mul_apply, cornerPeer_turn, ih]

theorem cornerMarkers_cover (i : Fin 24) :
    ∃ k ∈ cornerMarkers, i = k ∨ i = cornerPeer k ∨ i = cornerPeer (cornerPeer k) := by
  let k : Fin 24 := ⟨3 * (i.val / 3), by have := i.isLt; omega⟩
  refine ⟨k, (cornerMarkers_mem k).mpr (by dsimp [k]; omega), ?_⟩
  rcases (show i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 by omega) with h | h | h
  · left
    apply Fin.ext
    dsimp [k]
    omega
  · right; left
    apply Fin.ext
    dsimp [cornerPeer, k]
    omega
  · right; right
    apply Fin.ext
    dsimp [cornerPeer, k]
    omega

theorem corner_fixed_of_markers (w : List (Move 0))
    (hw : ∀ i ∈ cornerMarkers, eval cornerTurn w i = i) :
    eval cornerTurn w = 1 := by
  apply Equiv.ext
  intro i
  obtain ⟨k, hk, rfl | rfl | rfl⟩ := cornerMarkers_cover i
  · exact hw _ hk
  · rw [cornerPeer_word, hw k hk, Equiv.Perm.one_apply]
  · rw [cornerPeer_word, cornerPeer_word, hw k hk, Equiv.Perm.one_apply]

end Rubik.Cube
