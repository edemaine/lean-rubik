module

public import Rubik.OddHTMKernelPhaseFacts
public import Rubik.OddHTMCornerModel
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! The cubie action of each face turn is recorded as swaps and orientation
increments. There are only 18 rows to check against the sticker move table. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

def swapProduct {n : Nat} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => 1
  | (a, b) :: swaps => Equiv.swap a b * swapProduct swaps

theorem sign_swapProduct {n : Nat} (swaps : List (Fin n × Fin n))
    (h : ∀ p ∈ swaps, p.1 ≠ p.2) :
    Equiv.Perm.sign (swapProduct swaps) = (-1 : ℤˣ) ^ swaps.length := by
  induction swaps with
  | nil => simp [swapProduct]
  | cons p swaps ih =>
    obtain ⟨a, b⟩ := p
    have hab := h (a, b) List.mem_cons_self
    rw [swapProduct, map_mul, Equiv.Perm.sign_swap hab, ih (fun p hp => h p (List.mem_cons_of_mem _ hp)),
      List.length_cons, pow_succ, mul_comm]

structure CubieMove where
  cornerSwaps : List (CornerIndex × CornerIndex)
  cornerTwists : Vector CornerTwist 8
  edgeSwaps : List (EdgeIndex × EdgeIndex)
  edgeFlips : Vector EdgeOrientation 12

def CubieMove.valid (data : CubieMove) : Prop :=
  (data.cornerSwaps.all (fun p => p.1 != p.2) = true) ∧
  (data.edgeSwaps.all (fun p => p.1 != p.2) = true) ∧
  data.cornerSwaps.length = data.edgeSwaps.length ∧
  (∑ i : CornerIndex, data.cornerTwists[i.val]) = 0 ∧
  (∑ i : EdgeIndex, data.edgeFlips[i.val]) = 0

def CubieMove.corner (data : CubieMove) (h : data.valid) : CornerAction :=
  ⟨swapProduct data.cornerSwaps, fun i => data.cornerTwists[i.val], h.2.2.2.1⟩

def CubieMove.edge (data : CubieMove) (h : data.valid) : EdgeAction :=
  ⟨swapProduct data.edgeSwaps, fun i => data.edgeFlips[i.val], h.2.2.2.2⟩

theorem CubieMove.sign_eq (data : CubieMove) (h : data.valid) :
    Equiv.Perm.sign (data.corner h).piece = Equiv.Perm.sign (data.edge h).piece := by
  unfold CubieMove.corner CubieMove.edge
  rw [sign_swapProduct data.cornerSwaps (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp h.1 p hp)),
    sign_swapProduct data.edgeSwaps (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp h.2.1 p hp)),
    h.2.2.1]

def cornerAddresses : Fin 8 → Fin 3 → Fin 54 := ![
  ![28, 29, 27],
  ![49, 48, 50],
  ![31, 30, 32],
  ![52, 53, 51],
  ![20, 19, 21],
  ![41, 42, 40],
  ![23, 24, 22],
  ![44, 43, 45]]

def edgeAddresses : Fin 12 → Fin 2 → Fin 54 := ![
  ![8, 9],
  ![26, 25],
  ![47, 46],
  ![10, 11],
  ![13, 14],
  ![34, 35],
  ![15, 16],
  ![36, 37],
  ![3, 4],
  ![18, 17],
  ![39, 38],
  ![5, 6]]

def cubieMoves : Vector CubieMove 18 := #v[
  ⟨[(1, 5), (1, 7), (1, 3)], #v[0, 1, 0, 2, 0, 2, 0, 1], [(2, 5), (2, 10), (2, 7)], #v[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0]⟩,
  ⟨[(1, 7), (3, 5)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(2, 10), (5, 7)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(1, 3), (1, 7), (1, 5)], #v[0, 1, 0, 2, 0, 2, 0, 1], [(2, 7), (2, 10), (2, 5)], #v[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0]⟩,
  ⟨[(0, 4), (0, 6), (0, 2)], #v[2, 0, 1, 0, 1, 0, 2, 0], [(1, 4), (1, 9), (1, 6)], #v[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0]⟩,
  ⟨[(0, 6), (2, 4)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(1, 9), (4, 6)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(0, 2), (0, 6), (0, 4)], #v[2, 0, 1, 0, 1, 0, 2, 0], [(1, 6), (1, 9), (1, 4)], #v[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0]⟩,
  ⟨[(0, 1), (0, 3), (0, 2)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(0, 2), (0, 3), (0, 1)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(0, 3), (1, 2)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(0, 3), (1, 2)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(0, 2), (0, 3), (0, 1)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(0, 1), (0, 3), (0, 2)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(4, 5), (4, 7), (4, 6)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(8, 10), (8, 11), (8, 9)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(4, 7), (5, 6)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(8, 11), (9, 10)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(4, 6), (4, 7), (4, 5)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(8, 9), (8, 11), (8, 10)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(2, 3), (2, 7), (2, 6)], #v[0, 0, 2, 1, 0, 0, 1, 2], [(3, 7), (3, 11), (3, 6)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(2, 7), (3, 6)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(3, 11), (6, 7)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(2, 6), (2, 7), (2, 3)], #v[0, 0, 2, 1, 0, 0, 1, 2], [(3, 6), (3, 11), (3, 7)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(0, 1), (0, 5), (0, 4)], #v[1, 2, 0, 0, 2, 1, 0, 0], [(0, 5), (0, 8), (0, 4)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(0, 5), (1, 4)], #v[0, 0, 0, 0, 0, 0, 0, 0], [(0, 8), (4, 5)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨[(0, 4), (0, 5), (0, 1)], #v[1, 2, 0, 0, 2, 1, 0, 0], [(0, 4), (0, 8), (0, 5)], #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
]

def cornerAddress (e : CornerSticker) : Fin 54 :=
  cornerAddresses e.1 ⟨e.2.val, ZMod.val_lt e.2⟩

def edgeAddress (e : EdgeSticker) : Fin 54 :=
  edgeAddresses e.1 ⟨e.2.val, ZMod.val_lt e.2⟩

theorem cornerAddress_agrees (e : CornerSticker) : stickerAt (cornerAddress e) = cornerSticker e := by
  obtain ⟨i, b⟩ := e
  fin_cases i <;> fin_cases b <;> decide +kernel

theorem edgeAddress_agrees (e : EdgeSticker) : stickerAt (edgeAddress e) = edgeSticker e := by
  obtain ⟨i, b⟩ := e
  fin_cases i <;> fin_cases b <;> decide +kernel

def cubieMove (t : Fin 18) : CubieMove := cubieMoves[t.val]

theorem cubieMove_valid (t : Fin 18) : (cubieMove t).valid := by
  fin_cases t <;> unfold CubieMove.valid <;> decide +kernel

def cornerMove (t : Fin 18) : CornerAction := (cubieMove t).corner (cubieMove_valid t)
def edgeMove (t : Fin 18) : EdgeAction := (cubieMove t).edge (cubieMove_valid t)

private def checkCubies (t : Fin 18) : Bool :=
  let moves := moveImages t
  (cornerStickers.all fun e =>
    moves[(cornerAddress e).val] == cornerAddress ((cornerMove t).onSticker e)) &&
  (edgeStickers.all fun e =>
    moves[(edgeAddress e).val] == edgeAddress ((edgeMove t).onSticker e)) &&
  ((List.finRange 54).all fun i =>
    if pieceArity (stickerAt i) = 1 then moves[i.val] == i else true)

set_option maxRecDepth 8192 in
private theorem checkCubies_true (t : Fin 18) : checkCubies t = true := by
  fin_cases t <;> decide +kernel

theorem cornerMove_agrees (t : Fin 18) (e : CornerSticker) :
    cornerSticker ((cornerMove t).onSticker e) = action (turnAt t) (cornerSticker e) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checkCubies_true t)).1).1
  have he := beq_iff_eq.mp (List.all_eq_true.mp h e (mem_cornerStickers e))
  rw [← cornerAddress_agrees ((cornerMove t).onSticker e), ← he, move_matches, cornerAddress_agrees]

theorem edgeMove_agrees (t : Fin 18) (e : EdgeSticker) :
    edgeSticker ((edgeMove t).onSticker e) = action (turnAt t) (edgeSticker e) := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checkCubies_true t)).1).2
  have he := beq_iff_eq.mp (List.all_eq_true.mp h e (mem_edgeStickers e))
  rw [← edgeAddress_agrees ((edgeMove t).onSticker e), ← he, move_matches, edgeAddress_agrees]

theorem move_fixes_center (t : Fin 18) (s : Sticker 0) (hs : pieceArity s = 1) :
    action (turnAt t) s = s := by
  obtain ⟨i, rfl⟩ := stickerAt_surjective s
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checkCubies_true t)).2 i (List.mem_finRange i)
  have he : (moveImages t)[i.val] = i := beq_iff_eq.mp (by simpa only [ite_eq_left hs] using h)
  rw [← move_matches t i, he]

end Rubik.Cube.Odd.HTM.WordCertificate
