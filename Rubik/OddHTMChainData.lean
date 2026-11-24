module

public import Rubik.OddHTMStabilizer
public meta import Rubik.OddHTMStabilizer
public import Rubik.OddHTMCoset
public meta import Rubik.OddHTMCoset
import Mathlib.Tactic

/-! Verify the subgroup orders from straight-line certificates in the
actual face-turn model. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def coordDigit : Coord 0 → ℕ
  | none => 0
  | some (_, false) => 1
  | some (_, true) => 2

def stickerAddress (s : Sticker 0) : ℕ :=
  let ((x, y, z), a, b) := s.val
  let major := match a with | .x => 0 | .y => 1 | .z => 2
  ((coordDigit x * 3 + coordDigit y) * 3 + coordDigit z) * 6 + 2 * major + b.toNat

def stickerIndices : Array ℕ :=
  (List.range 162).map (fun a => referenceStickers.findIdx (fun s => stickerAddress s == a)) |>.toArray

def stickerIndex (s : Sticker 0) : ℕ := stickerIndices[stickerAddress s]?.getD 0

set_option maxRecDepth 4096 in
private theorem stickerIndex_check :
    (referenceStickers.all fun s => stickerIndex s == referenceStickers.idxOf s) = true := by
  decide +native

theorem stickerIndex_eq (s : Sticker 0) : stickerIndex s = referenceStickers.idxOf s :=
  beq_iff_eq.mp (List.all_eq_true.mp stickerIndex_check s (mem_referenceStickers s))

def readImage (a : Array (Sticker 0)) (s : Sticker 0) : Sticker 0 :=
  a[stickerIndex s]?.getD s

theorem readImage_eq (f : Sticker 0 → Sticker 0) (s : Sticker 0) :
    readImage (referenceStickers.map f).toArray s = f s := by
  have hi := List.idxOf_lt_length_of_mem (mem_referenceStickers s)
  simp only [readImage, stickerIndex_eq, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem hi, List.getElem_idxOf, Option.map_some, Option.getD_some]

/-- Cache every image of a permutation and its inverse once for all lookups. -/
def cachedPerm (p : PositionPerm) : PositionPerm :=
  let forward := (referenceStickers.map p).toArray
  let backward := (referenceStickers.map p.symm).toArray
  { toFun := readImage forward
    invFun := readImage backward
    left_inv := fun s => by simp only [forward, backward, readImage_eq]; exact p.symm_apply_apply s
    right_inv := fun s => by simp only [forward, backward, readImage_eq]; exact p.apply_symm_apply s }

set_option maxRecDepth 4096 in
theorem cachedPerm_eq (p : PositionPerm) : cachedPerm p = p := by
  apply Equiv.ext
  intro s
  change readImage (referenceStickers.map p).toArray s = p s
  exact readImage_eq p s

def register (prior : Array PositionPerm) (i : ℕ) : PositionPerm :=
  prior[i]?.getD 1

def operand (prior : Array PositionPerm) : Int → PositionPerm
  | .ofNat i => register prior i
  | .negSucc i => (register prior (i + 1))⁻¹

/-- Each command appends one permutation, given by the product of previously
stored permutations or their inverses. -/
def runScript : List (List Int) → Array PositionPerm → Array PositionPerm
  | [], prior => prior
  | args :: rest, prior =>
    runScript rest (prior.push (cachedPerm (eval (operand prior) args)))

def generatorSet (source : List Turn) : Set PositionPerm := {p | p ∈ source.map action}

def runChain (source : List Turn) (script : List (List Int))
    (rows : List (ℕ × List ℕ)) : StabilizerChain :=
  let bank := runScript script (#[1] ++ (source.map action).toArray)
  rows.map fun row =>
    ⟨referenceStickers[row.1]?.getD (faceCenter (.x, true)), row.2.map (register bank)⟩

private theorem register_mem {G : Subgroup PositionPerm} {prior : Array PositionPerm}
    (hp : ∀ a ∈ prior, a ∈ G) (i : ℕ) : register prior i ∈ G := by
  by_cases hi : i < prior.size
  · rw [register, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact hp _ (Array.getElem_mem hi)
  · simp only [register, Array.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none]
    exact one_mem G

private theorem operand_mem {G : Subgroup PositionPerm} {prior : Array PositionPerm}
    (hp : ∀ a ∈ prior, a ∈ G) (i : Int) : operand prior i ∈ G := by
  cases i with
  | ofNat j => exact register_mem hp j
  | negSucc j => exact inv_mem (register_mem hp (j + 1))

private theorem eval_operand_mem {G : Subgroup PositionPerm} {prior : Array PositionPerm}
    (hp : ∀ a ∈ prior, a ∈ G) (args : List Int) : eval (operand prior) args ∈ G := by
  induction args with
  | nil => rw [eval_nil]; exact one_mem G
  | cons a tail ih => rw [eval_cons]; exact mul_mem ih (operand_mem hp a)

theorem runScript_mem (G : Subgroup PositionPerm) (script : List (List Int))
    (prior : Array PositionPerm) (hp : ∀ a ∈ prior, a ∈ G) :
    ∀ a ∈ runScript script prior, a ∈ G := by
  induction script generalizing prior with
  | nil => exact hp
  | cons args rest ih =>
    apply ih
    intro a ha
    rcases Array.mem_push.mp ha with ha | ha
    · exact hp a ha
    · rw [ha, cachedPerm_eq]
      exact eval_operand_mem hp args

theorem runChain_mem (source : List Turn) (script : List (List Int)) (rows : List (ℕ × List ℕ)) :
    ∀ g ∈ (runChain source script rows).representatives, g ∈ Subgroup.closure (generatorSet source) := by
  intro g hg
  simp only [StabilizerChain.representatives, runChain, List.flatMap_map, List.mem_flatMap,
    List.mem_map] at hg
  obtain ⟨r, _, i, _, rfl⟩ := hg
  apply register_mem (runScript_mem _ _ _ ?_)
  intro a ha
  simp only [Array.mem_append, List.mem_toArray, List.mem_singleton] at ha
  rcases ha with rfl | ha
  · exact one_mem _
  · exact Subgroup.subset_closure ha

def cubeScript : List (List Int) := [
  [7, 1, 9],
  [19, 19, 3, -19],
  [1, 20, 1],
  [20, 2, -20, 2, -21],
  [-22, -21, 22, 21],
  [22, 23, -22],
  [19, 2, 19, 2, -19, 1, -20, -20, -21, -21, -22, -22],
  [25, 23, 25, 23, -25, 23],
  [8, 1, 7, 3, 8, 2, -19, 3, -19],
  [9, 2, 7, 2, 7, 1, -19, 1, -20, -20, -21],
  [13, 7, 15, 7, 1, 8, -19, -20, -20, 2],
  [29, 21, -29, -21, 24],
  [30, 26, -30, -26],
  [20, 29, 3, -29, -21],
  [15, 8, 2, 15, 2, 8, -19, 3, -19, 3, -29, -21, -22],
  [33, 23, -33, -28, 24, -25, -28, 23],
  [-26, -26, 34, 26],
  [4, 10, 6, 13, 1, -19, 1, -22, -29, -32],
  [5, 8, 17, 14, 8, 2, -33, -33, -36, 23, -27, -33, -30, 23, -27, 24, -30, -25],
  [37, 23, 24, -28, -37, 34, 24, -30, 24, 34],
  [4, 7],
  [4, 8],
  [4, 9],
  [4, 16],
  [4, 17],
  [4, 18],
  [5, 7],
  [5, 9],
  [5, 13],
  [5, 15],
  [5, 19],
  [6, 10],
  [6, 12],
  [6, 15],
  [13, 1],
  [13, 2],
  [13, 3],
  [13, 20],
  [13, 21],
  [14, 1],
  [14, 2],
  [14, 3],
  [14, 8],
  [14, 9],
  [14, 22],
  [15, 9],
  [55, 8],
  [55, 9],
  [55, 14],
  [55, 20],
  [58, 15],
  [7, 19],
  [8, 2],
  [8, 3],
  [8, 19],
  [8, 20],
  [8, 21],
  [8, 22],
  [8, 32],
  [9, 2],
  [9, 3],
  [9, 29],
  [72, 7],
  [72, 8],
  [73, 9],
  [19, 1],
  [19, 2],
  [19, 3],
  [19, 20],
  [19, 21],
  [19, 29],
  [84, 19],
  [85, 29],
  [86, 19],
  [86, 20],
  [86, 29],
  [89, 2],
  [89, 19],
  [1, 21],
  [1, 29],
  [1, 32],
  [2, 20],
  [2, 29],
  [3, 21],
  [20, 20],
  [21, 21],
  [21, 29],
  [29, 22],
  [29, 29],
  [29, 32],
  [105, 29],
  [22, 22],
  [22, 32],
  [32, 22],
  [36, 33],
  [36, 36],
  [113, 27],
  [113, 33],
  [114, 23],
  [114, 24],
  [114, 26],
  [114, 27],
  [114, 30],
  [114, 34],
  [115, 24],
  [115, 28],
  [115, 33],
  [115, 35],
  [115, 36],
  [115, 37],
  [117, 28],
  [118, 37],
  [120, 33],
  [124, 36],
  [127, 37],
  [129, 37],
  [33, 27],
  [33, 33],
  [135, 23],
  [135, 24],
  [135, 28],
  [135, 31],
  [135, 33],
  [135, 35],
  [135, 37],
  [136, 25],
  [136, 27],
  [137, 27],
  [137, 33],
  [139, 28],
  [139, 33],
  [139, 37],
  [140, 37],
  [141, 33],
  [148, 37],
  [149, 37],
  [27, 23],
  [27, 24],
  [27, 28],
  [27, 31],
  [27, 35],
  [27, 37],
  [155, 27],
  [155, 31],
  [157, 28],
  [157, 37],
  [158, 24],
  [158, 35],
  [158, 37],
  [162, 27],
  [163, 37],
  [164, 28],
  [165, 27],
  [170, 37],
  [25, 23],
  [25, 24],
  [25, 25],
  [25, 30],
  [25, 31],
  [25, 37],
  [173, 37],
  [174, 28],
  [174, 37],
  [176, 24],
  [176, 35],
  [176, 37],
  [180, 37],
  [181, 28],
  [182, 25],
  [186, 37],
  [37, 23],
  [37, 24],
  [37, 28],
  [37, 31],
  [37, 35],
  [37, 37],
  [189, 31],
  [191, 28],
  [191, 37],
  [192, 24],
  [192, 35],
  [192, 37],
  [196, 37],
  [197, 28],
  [28, 23],
  [28, 24],
  [28, 26],
  [28, 30],
  [28, 34],
  [204, 31],
  [206, 24],
  [206, 38],
  [207, 38],
  [208, 24],
  [209, 28],
  [210, 38],
  [23, 24],
  [23, 30],
  [23, 34],
  [24, 30],
  [216, 24],
  [216, 38],
  [217, 38],
  [218, 24],
  [220, 38],
  [26, 26],
  [26, 30],
  [30, 38],
  [34, 38],
  [225, 26],
  [226, 38],
  [38, 31],
  [38, 35],
  [38, 38],
  [230, 35],
  [230, 38],
  [234, 38],
  [35, 31],
  [35, 35],
  [236, 35],
  [238, 35],
]

def cubeRows : List (ℕ × List ℕ) := [
  (20, [0, 4, 5, 6, 10, 11, 12, 16, 17, 18, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]),
  (23, [0, 13, 14, 15, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69]),
  (28, [0, 7, 8, 9, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83]),
  (31, [0, 19, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96]),
  (41, [0, 1, 2, 3, 20, 97, 98, 99, 100, 101, 102, 103]),
  (44, [0, 21, 29, 104, 105, 106, 107, 108, 109]),
  (49, [0, 22, 32, 110, 111, 112]),
  (52, [0]),
  (3, [0, 36, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134]),
  (5, [0, 33, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154]),
  (8, [0, 27, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172]),
  (10, [0, 25, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188]),
  (18, [0, 37, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202]),
  (26, [0, 28, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214]),
  (39, [0, 23, 24, 215, 216, 217, 218, 219, 220, 221, 222, 223]),
  (47, [0, 26, 30, 34, 224, 225, 226, 227, 228, 229]),
  (13, [0, 38, 230, 231, 232, 233, 234, 235]),
  (15, [0, 35, 236, 237, 238, 239]),
  (34, [0, 31]),
]

def phaseTwoScript : List (List Int) := [
  [6, 9, 8],
  [9, 11, 9, 11, 9, 11],
  [8, 9, 6],
  [11, 13, 11, -12],
  [14, 14],
  [12, 12, 14, -12, -14, -15, -15, -15, -15],
  [7, 9, 6, 9, 7, 13, 9, 11, -12, -12, -14, -15, -15, -15],
  [3, 9, 5],
  [9, 18, 9],
  [11, 19, 11, -12, -14],
  [15, 20, -15, -17],
  [21, 21],
  [16, 21, -17, -21],
  [22, 23],
  [16, 17, 21, 16, -23, -21],
  [5, 9, 3],
  [9, 26, 9],
  [11, 27, 11],
  [12, 28, -12, -14, -20, -20],
  [17, 21, -29, 16, -21],
  [24, 30, 24, -25],
  [25, 31, -25, 31],
  [1, 9],
  [2, 9],
  [3, 18],
  [3, 20],
  [3, 21],
  [35, 7],
  [6, 11],
  [6, 20],
  [6, 28],
  [9, 11],
  [9, 13],
  [12, 12],
  [12, 14],
  [12, 15],
  [12, 17],
  [12, 21],
  [15, 15],
  [15, 16],
  [15, 21],
  [49, 29],
  [16, 17],
  [16, 22],
  [21, 23],
  [21, 30],
  [22, 30],
  [57, 30],
  [25, 25],
  [59, 31],
  [32, 32],
]

def phaseTwoRows : List (ℕ × List ℕ) := [
  (34, [0, 1, 10, 33]),
  (13, [0, 2, 34]),
  (8, [0, 3, 4, 5, 35, 36, 37, 38]),
  (3, [0, 6, 7, 8, 39, 40, 41]),
  (5, [0, 9, 18, 26, 42, 43]),
  (10, [0, 11, 13, 19, 27]),
  (19, [0, 12, 28, 44, 45, 46, 47, 48]),
  (15, [0, 14]),
  (22, [0, 15, 20, 49, 50, 51, 52]),
  (30, [0, 16, 17, 29, 53, 54]),
  (17, [0, 21, 55, 56]),
  (27, [0, 22, 23, 57, 58]),
  (25, [0, 24, 30]),
  (40, [0, 25, 59, 60]),
  (38, [0, 31]),
  (43, [0, 32, 61]),
]

/-- The certificate covers the group generated by all outer face turns. -/
def cubeChain : StabilizerChain := runChain turns cubeScript cubeRows

/-- The certificate covers the group generated by the ten phase-two moves. -/
def phaseTwoChain : StabilizerChain := runChain phaseTwoMoves phaseTwoScript phaseTwoRows

def cubeGroup : Subgroup PositionPerm := Subgroup.closure (generatorSet turns)

def phaseTwoGroup : Subgroup PositionPerm := Subgroup.closure (generatorSet phaseTwoMoves)

def verifies (chain : StabilizerChain) (source : List Turn) (expected : ℕ) : Bool :=
  chain.check && chain.separated && source.all (fun t => chain.sift (action t)) &&
    (chain.order == expected)

theorem order_of_certificate (source : List Turn) (script : List (List Int))
    (rows : List (ℕ × List ℕ)) (expected : ℕ)
    (h : verifies (runChain source script rows) source expected = true) :
    Nat.card (Subgroup.closure (generatorSet source)) = expected := by
  simp only [verifies, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hc, hd⟩, hs⟩, he⟩ := h
  refine (StabilizerChain.order_subgroup _ _ hc hd ?_ (runChain_mem _ _ _)).trans he
  intro g hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
  exact hs t ht

theorem chainGroup_eq {source : List Turn} {script : List (List Int)}
    {rows : List (ℕ × List ℕ)} {expected : ℕ}
    (h : verifies (runChain source script rows) source expected = true) :
    Subgroup.closure (generatorSet source) = (runChain source script rows).generated := by
  simp only [verifies, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hc, _⟩, hs⟩, _⟩ := h
  apply StabilizerChain.generated_eq_closure _ _ hc _ (runChain_mem _ _ _)
  intro g hg
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hg
  exact hs t ht

set_option maxRecDepth 16384 in
theorem cubeChain_verified : verifies cubeChain turns 43252003274489856000 = true := by
  decide +native

set_option maxRecDepth 16384 in
theorem phaseTwoChain_verified : verifies phaseTwoChain phaseTwoMoves 19508428800 = true := by
  decide +native

theorem cubeGroup_order : Nat.card cubeGroup = 43252003274489856000 :=
  order_of_certificate turns cubeScript cubeRows _ cubeChain_verified

theorem phaseTwoGroup_order : Nat.card phaseTwoGroup = 19508428800 :=
  order_of_certificate phaseTwoMoves phaseTwoScript phaseTwoRows _ phaseTwoChain_verified

theorem cubeGroup_products (p : PositionPerm) : p ∈ cubeGroup ↔ p ∈ cubeChain.products := by
  have h : cubeGroup = cubeChain.generated := chainGroup_eq cubeChain_verified
  have hcheck : cubeChain.check = true := by
    have h := cubeChain_verified
    simp only [verifies, Bool.and_eq_true] at h
    exact h.1.1.1
  rw [h, cubeChain.products_eq_generated hcheck p]

end Rubik.Cube.Odd.HTM
