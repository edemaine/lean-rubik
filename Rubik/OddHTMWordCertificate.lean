module

public import Rubik.OddHTMCoset
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! An offline certificate records sticker images as small integers. Lean
checks compositions of those images and uses the result in the face-turn
model. Each checked product can be reused without unfolding its history. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

abbrev Images := Vector (Fin 54) 54

theorem stickerCount : referenceStickers.length = 54 := by decide +kernel
theorem turnCount : turns.length = 18 := by decide +kernel

def stickerAt (i : Fin 54) : Sticker 0 :=
  referenceStickers[i.val]'(stickerCount.symm ▸ i.isLt)

theorem stickerAt_surjective : Function.Surjective stickerAt := by
  intro s
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (mem_referenceStickers s)
  exact ⟨⟨i, stickerCount ▸ hi⟩, he⟩

private theorem stickerAt_list : (List.finRange 54).map stickerAt = referenceStickers := by
  apply List.ext_getElem
  · simp [stickerCount]
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_finRange, stickerAt]
    rfl

def turnAt (i : Fin 18) : Turn :=
  turns[i.val]'(turnCount.symm ▸ i.isLt)

def Matches (images : Images) (p : PositionPerm) : Prop :=
  ∀ i : Fin 54, stickerAt images[i.val] = p (stickerAt i)

theorem Matches.eq {images : Images} {p q : PositionPerm}
    (hp : Matches images p) (hq : Matches images q) : p = q := by
  apply Equiv.ext
  intro s
  obtain ⟨i, rfl⟩ := stickerAt_surjective s
  exact (hp i).symm.trans (hq i)

def identity : Images := Vector.ofFn id

def compose (a b : Images) : Images := Vector.ofFn fun i =>
  a[(b[i.val]).val]

theorem identity_matches : Matches identity 1 := by
  intro i
  simp only [identity, Vector.getElem_ofFn, Fin.eta, id, Equiv.Perm.one_apply]

theorem compose_matches {a b : Images} {p q : PositionPerm}
    (ha : Matches a p) (hb : Matches b q) : Matches (compose a b) (p * q) := by
  intro i
  simp only [compose, Vector.getElem_ofFn, Equiv.Perm.mul_apply]
  rw [ha, hb]

/-- Check a product supplied by the certificate generator. The result can
be referenced by name in later checks, regardless of how its inputs arose. -/
theorem product_matches {a b result : Images} {p q : PositionPerm}
    (ha : Matches a p) (hb : Matches b q) (h : compose a b = result) : Matches result (p * q) :=
  h ▸ compose_matches ha hb

theorem inverse_matches {a b : Images} {p : PositionPerm}
    (ha : Matches a p) (h : compose a b = identity) : Matches b p⁻¹ := by
  intro i
  have hi := congrArg (fun row : Images => row[i.val]) h
  simp only [compose, identity, Vector.getElem_ofFn, Fin.eta, id] at hi
  have hp := ha b[i.val]
  rw [hi] at hp
  change stickerAt b[i.val] = p.symm (stickerAt i)
  rw [hp, Equiv.symm_apply_apply]

def phaseOfInverseImages (images : Images) : List (Option Axis) :=
  (List.finRange 54).map fun i => phaseLabel (stickerAt images[i.val])

theorem phaseOfInverseImages_eq {p : PositionPerm} {images : Images}
    (h : Matches images p⁻¹) : phaseOfInverseImages images = phaseOne p := by
  unfold phaseOfInverseImages phaseOne
  rw [← stickerAt_list, List.map_map]
  apply List.map_congr_left
  intro i _
  exact congrArg phaseLabel (h i)

def moveTable : Vector Images 18 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 46, 47, 38, 39, 34, 35, 48, 50, 49, 40, 42, 41, 36, 37, 51, 53, 52, 43, 45, 44],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 34, 35, 46, 47, 51, 52, 53, 48, 49, 50, 38, 39, 43, 44, 45, 40, 41, 42],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 46, 47, 36, 37, 43, 45, 44, 51, 53, 52, 34, 35, 40, 42, 41, 48, 50, 49],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 25, 26, 17, 18, 13, 14, 27, 29, 28, 19, 21, 20, 15, 16, 30, 32, 31, 22, 24, 23, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 13, 14, 25, 26, 30, 31, 32, 27, 28, 29, 17, 18, 22, 23, 24, 19, 20, 21, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 18, 25, 26, 15, 16, 22, 24, 23, 30, 32, 31, 13, 14, 19, 21, 20, 27, 29, 28, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 26, 25, 47, 46, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 11, 10, 32, 31, 30, 53, 52, 51, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 9, 8, 29, 28, 27, 50, 49, 48],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 46, 47, 51, 52, 53, 48, 49, 50, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 25, 26, 30, 31, 32, 27, 28, 29],
  #v[0, 1, 2, 3, 4, 5, 6, 7, 47, 46, 26, 25, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 9, 8, 50, 49, 48, 29, 28, 27, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 11, 10, 53, 52, 51, 32, 31, 30],
  #v[0, 1, 2, 18, 17, 39, 38, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 6, 5, 24, 23, 22, 45, 44, 43, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 4, 3, 21, 20, 19, 42, 41, 40, 46, 47, 48, 49, 50, 51, 52, 53],
  #v[0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 38, 39, 43, 44, 45, 40, 41, 42, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 17, 18, 22, 23, 24, 19, 20, 21, 46, 47, 48, 49, 50, 51, 52, 53],
  #v[0, 1, 2, 39, 38, 18, 17, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 4, 3, 42, 41, 40, 21, 20, 19, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 6, 5, 45, 44, 43, 24, 23, 22, 46, 47, 48, 49, 50, 51, 52, 53],
  #v[0, 1, 2, 3, 4, 36, 37, 7, 8, 9, 15, 16, 12, 13, 14, 5, 6, 17, 18, 19, 20, 21, 44, 43, 45, 25, 26, 27, 28, 29, 23, 22, 24, 33, 34, 35, 10, 11, 38, 39, 40, 41, 42, 52, 51, 53, 46, 47, 48, 49, 50, 31, 30, 32],
  #v[0, 1, 2, 3, 4, 10, 11, 7, 8, 9, 5, 6, 12, 13, 14, 36, 37, 17, 18, 19, 20, 21, 51, 52, 53, 25, 26, 27, 28, 29, 43, 44, 45, 33, 34, 35, 15, 16, 38, 39, 40, 41, 42, 30, 31, 32, 46, 47, 48, 49, 50, 22, 23, 24],
  #v[0, 1, 2, 3, 4, 15, 16, 7, 8, 9, 36, 37, 12, 13, 14, 10, 11, 17, 18, 19, 20, 21, 31, 30, 32, 25, 26, 27, 28, 29, 52, 51, 53, 33, 34, 35, 5, 6, 38, 39, 40, 41, 42, 23, 22, 24, 46, 47, 48, 49, 50, 44, 43, 45],
  #v[0, 1, 2, 34, 35, 5, 6, 7, 13, 14, 10, 11, 12, 3, 4, 15, 16, 17, 18, 41, 40, 42, 22, 23, 24, 25, 26, 20, 19, 21, 30, 31, 32, 33, 8, 9, 36, 37, 38, 39, 49, 48, 50, 43, 44, 45, 46, 47, 28, 27, 29, 51, 52, 53],
  #v[0, 1, 2, 8, 9, 5, 6, 7, 3, 4, 10, 11, 12, 34, 35, 15, 16, 17, 18, 48, 49, 50, 22, 23, 24, 25, 26, 40, 41, 42, 30, 31, 32, 33, 13, 14, 36, 37, 38, 39, 27, 28, 29, 43, 44, 45, 46, 47, 19, 20, 21, 51, 52, 53],
  #v[0, 1, 2, 13, 14, 5, 6, 7, 34, 35, 10, 11, 12, 8, 9, 15, 16, 17, 18, 28, 27, 29, 22, 23, 24, 25, 26, 49, 48, 50, 30, 31, 32, 33, 3, 4, 36, 37, 38, 39, 20, 19, 21, 43, 44, 45, 46, 47, 41, 40, 42, 51, 52, 53]
]


def moveImages (t : Fin 18) : Images := moveTable[t.val]

private def checkMove (t : Fin 18) : Bool :=
  (List.finRange 54).all fun i =>
    (stickerAt (moveImages t)[i.val]).val == (action (turnAt t) (stickerAt i)).val

set_option maxRecDepth 8192 in
private theorem checkMove_true (t : Fin 18) : checkMove t = true := by
  fin_cases t <;> decide +kernel

theorem move_matches (t : Fin 18) : Matches (moveImages t) (action (turnAt t)) := by
  intro i
  exact Subtype.ext (beq_iff_eq.mp (List.all_eq_true.mp (checkMove_true t) i (List.mem_finRange i)))

def wordImages : List (Fin 18) → Images
  | [] => identity
  | t :: rest => compose (wordImages rest) (moveImages t)

theorem word_matches (word : List (Fin 18)) :
    Matches (wordImages word) (eval action (word.map turnAt)) := by
  induction word with
  | nil => simpa only [wordImages, List.map_nil, eval_nil] using identity_matches
  | cons t rest ih =>
    simpa only [wordImages, List.map_cons, eval_cons] using compose_matches ih (move_matches t)

theorem solvedBy_of_images {budget : Nat} {p : PositionPerm} {images : Images}
    (hp : Matches images p) (word : List (Fin 18)) (hlen : word.length ≤ budget)
    (h : compose (wordImages word) images = identity) : SolvedBy budget p := by
  refine ⟨word.map turnAt, by simpa only [List.length_map] using hlen, ?_⟩
  exact (product_matches (word_matches word) hp h).eq identity_matches

end Rubik.Cube.Odd.HTM.WordCertificate
