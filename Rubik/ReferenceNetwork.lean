module

public import Rubik.Speffz
public import Rubik.Permnet61
public meta import Rubik.Speffz
public meta import Rubik.Permnet61

/-! Check the geometric meanings of the permnet61 words from Appendix F on the
six-by-six reference cube, including that they fix all other stickers. -/

@[expose] public section

namespace Rubik.Cube

/-- Embed the wire labels of a representative subnetwork into the 24-wire orbit. -/
def embedSwaps {n : ℕ} (hn : n ≤ 24) (swaps : List (Fin n × Fin n)) :
    List (Fin 24 × Fin 24) :=
  swaps.map fun (a, b) => (a.castLE hn, b.castLE hn)

def inReferenceOrbit (s : Sticker 2) : Bool :=
  (List.finRange 24).any fun i => s.val == (speffz 1 2 i).val

def checkReferenceStage (text : String) (swaps : List (Fin 24 × Fin 24)) : Bool :=
  match parseReferenceWord text with
  | none => false
  | some word =>
    let perm := eval permutation word
    let wirePerm := eval (fun pair : Fin 24 × Fin 24 => Equiv.swap pair.1 pair.2) swaps
    (List.finRange 24).all (fun i => (perm (speffz 1 2 i)).val == (speffz 1 2 (wirePerm i)).val) &&
      ((moved word).filter (fun s : Sticker 2 => inReferenceOrbit s = false)).card == 0

theorem checkReferenceStage_sound (text : String) (swaps : List (Fin 24 × Fin 24))
    (h : checkReferenceStage text swaps = true) :
    ∃ word, parseReferenceWord text = some word ∧
      (∀ i : Fin 24, eval permutation word (speffz 1 2 i) =
        speffz 1 2 (eval (fun pair : Fin 24 × Fin 24 => Equiv.swap pair.1 pair.2) swaps i)) ∧
      (∀ s : Sticker 2, inReferenceOrbit s = false → eval permutation word s = s) := by
  unfold checkReferenceStage at h
  split at h
  · contradiction
  next word hparse =>
    obtain ⟨hperm, hfix⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨word, hparse, ?_, ?_⟩
    · intro i
      apply Subtype.ext
      exact beq_iff_eq.mp (List.all_eq_true.mp hperm i (List.mem_finRange i))
    · intro s hs
      exact fixes_of_moved_filter_empty word (fun p : Sticker 2 => inReferenceOrbit p = false)
        (beq_iff_eq.mp hfix) s hs

/-- The representative slice-turn words for the 24-to-8 splitter. -/
def words24to8 : List String :=
  ["R D B U 2B2 2R U' L' 3F' L U 2R' 2B2 U' L' 3F L B' D' R'",
   "B' R' D2 2F D2 F' 3R' D2 2F' D2 F 2L2 F' 3R F 2L2 R B",
   "R' F' B 2R' D2 3B L2 D2 2R 2D D2 L2 3B' D2 L2 2D' L2 B' F R",
   "L' B' D' R F U 2L' F2 R2 3U F2 R2 2L 2F R2 F2 3U' R2 2F' F2 U' F' R' D B L",
   "B D' L F U R U2 2U F2 3R U2 F2 2U' 2B' F2 U2 3R' F2 U2 2B R' U' F' L' D B'",
   "F U L' B D' R 2F' D2 B2 3R D2 B2 2F 2D B2 D2 3R' B2 2D' D2 R' D B' L U' F'",
   "R' D B L' U F 2R' U2 L2 3F U2 L2 2R 2U L2 U2 3F' L2 2U' U2 F' U' L B' D' R",
   "R' B' U L F' D 2R' F2 L2 3D F2 L2 2R 2F L2 F2 3D' L2 2F' F2 D' F L' U' B R",
   "B R' U L2 2L F2 3U L2 F2 2L' 2B' F2 L2 3U' F2 L2 2B U' R B'",
   "B' R' F D L D2 2D F2 3L D2 F2 2D' 2B F2 D2 3L' F2 D2 2B' L' D' F' R B",
   "B' L U F R' D R2 2R F2 3D R2 F2 2R' 2B' F2 R2 3D' F2 R2 2B D' R F' U' L' B",
   "2B D' U' 3F' D U 2B' D' U' 3F D U",
   "U' L D' 3B2 D R L 2F R' L' D' 3B2 D R L 2F' R' L' L' U",
   "R' F2 L2 3F' L2 2U L2 3F L2 2U' F2 R",
   "3F2 L 2B L' 3F2 L 2B' L'",
   "D2 2L' D2 3F D2 2L D2 3F'",
   "D2 2R' D2 3B D2 2R D2 3B'",
   "2F U2 3L U2 2F' U2 3L' U2",
   "D 2R D' 3B' D 2R' D' 3B",
   "R 2F R' 3U' R 2F' R' 3U",
   "D' 3R2 D 2L2 D' 3R2 D 2L2",
   "D2 2L D2 3F2 D2 2L' D2 3F2",
   "R2 2U R2 3B R2 2U' R2 3B'",
   "2B R' 3F2 R 2B' R' 3F2 R"]

/-- The representative slice-turn words for the 16-to-8 splitter. -/
def words16to8 : List String :=
  ["2R' 2U2 L' 3F L 2U2 2R 2B L' F' 2R' 3F' 2R F L 2B'",
   "F L R U' R 2L2 2F' R' F' 3U F R 2F R' 2L 2D F' 3U' F 2D' 2L U R' L' F'",
   "R2 2R2 D 2B' R2 3D R2 2B D' R2 2R' U2 2R 3D' 2R' U2 2R'",
   "L2 2B R 2L2 3U' L 2B 2D' L' 3U L 2D 2B' R' 2L2 L' 2B' L2",
   "U L F 2F U 2R 3D 2R' U' L2 2F' 2R L2 3D' 2R' L2 2F L2 2F' F' L' U'",
   "2B2 2L2 R 3U R 2F2 2D R' 3U' R 2D' 2F2 2L2 R2 2B2",
   "R 2B' R' L' D' 3F' D R L 2B R' L' D' 3F D L",
   "L2 2R 3D L2 2F2 L2 3D' L2 2F2 2R'",
   "3D L 2F L' 3D' L 2F' L'",
   "3F L 2U' L' 3F' L 2U L'",
   "2B L' 3F2 L 2B' L' 3F2 L",
   "3B U 2F U' 3B' U 2F' U'",
   "D 2R D' 3B' D 2R' D' 3B",
   "2F2 L' 3B2 L 2F2 L' 3B2 L",
   "B 2D B' 3R' B 2D' B' 3R",
   "2B2 L' 3F2 L 2B2 L' 3F2 L"]

/-- The representative slice-turn words for the 8-to-4 splitter. -/
def words8to4 : List String :=
  ["L 2F' L' 3B L 2F L' 3B'",
   "U 3F U 2B' U' 3F' U 2B U' U'",
   "L2 2F2 L 2F L' D' 3B D L 2F' L' D' 3B' D 2F2 L2",
   "2B' U' 3F U 2B U' 3F' U",
   "L 2F' L' 3B L 2F L' 3B'",
   "2F' L' 3B L 2F L' 3B' L",
   "U 2B' U' 3F U 2B U' 3F'"]

def checkReferenceNetwork {n : ℕ} (hn : n ≤ 24) (words : List String)
    (stages : List (List (Fin n × Fin n))) : Bool :=
  words.length == stages.length &&
    (words.zip stages).all (fun (word, stage) => checkReferenceStage word (embedSwaps hn stage))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The representative words implement the respective Appendix F permutations
and leave all stickers outside the representative orbit unchanged. -/
theorem permnet61_reference_check :
    checkReferenceNetwork (by decide) words24to8 Network.split24to8 = true ∧
    checkReferenceNetwork (by decide) words16to8 Network.split16to8 = true ∧
    checkReferenceNetwork (by decide) words8to4 Network.split8to4 = true := by
  constructor
  · decide +kernel
  · constructor <;> decide +kernel

end Rubik.Cube
