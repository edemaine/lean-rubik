module

public import Rubik.WholeCube
public import Rubik.Permnet72Color
public meta import Rubik.Physical61Data
public meta import Rubik.ExceptionalBatch
public meta import Rubik.Permnet72
import Mathlib.Tactic

/-! The geometric certificates for the 72-stage schedule. -/

@[expose] public section

namespace Rubik.Cube

open Network Filter

-- Words from brobdicube/nets/P72 in the paper's supplementary repository,
-- revision 41343d675d0716fbda48f849a53c8bd53f29a980. The files give the
-- stages in reverse application order.

def words24to12 : List String :=
  ["B 2D2 B' 3U' B 2D2 B' 3U",
   "U2 D 2L D' 3F' D 2L' D' 3F U2",
   "L2 3F L 2B2 L' 3F' L 2B2 L",
   "R2 3F R 2D2 R' 3F' R 2D2 R",
   "F D2 B 2U B' 3L' B 2U' B' 3L D2 F'",
   "B2 3R2 B 2D' B' 3R2 B 2D B",
   "R' 2B R' 3F2 R 2B' R' 3F2 R2",
   "F 3L2 F 2R2 F' 3L2 F 2R2 F2",
   "D' 2R' D' 3L' D 2R D' 3L D2",
   "F2 3D' F 2U F' 3D F 2U' F",
   "2F' U' 3B U 2F U' 3B' U",
   "R' 2U' R' 3D' R 2U R' 3D R2",
   "F' 2L2 F' 3R F 2L2 F' 3R' F2",
   "L2 2U2 L' 3D L 2U2 L' 3D' L'",
   "3L' F 2R F' 3L F 2R' F'",
   "R2 3D R 2U R' 3D' R 2U' R",
   "B' 2U' B' 3D2 B 2U B' 3D2 B2",
   "R2 B 2U' B' 3D2 B 2U B' 3D2 R2",
   "B 2D' B' 3R B 2D B' 3R'",
   "D2 2L' D' 3R2 D 2L D' 3R2 D'",
   "L2 2D2 L' 3U' L 2D2 L' 3U L'",
   "R 3B U 2F' U' 3B' U 2F U' R'",
   "D2 L 2B' L' 3F2 L 2B L' 3F2 D2",
   "F2 2U2 F' 3D' F 2U2 F' 3D F'",
   "L' 3U L 2B2 L' 3U' L 2B2",
   "B 2R' U' 3L U 2R U' 3L' U B'",
   "F2 3U2 F 2L F' 3U2 F 2L' F",
   "B' 2U2 B' 3D B 2U2 B' 3D' B2",
   "R' F 2D' F' 3U F 2D F' 3U' R",
   "D 2B2 D' 3F D 2B2 D' 3F'",
   "L2 3D2 L 2U2 L' 3D2 L 2U2 L",
   "U' 2F' U' 3B2 U 2F U' 3B2 U2"]

def words12to4Left : List String :=
  ["F2 2R' F' 3L F 2R F' 3L' F'",
   "2L F' 3R' F 2L' F' 3R F",
   "U' 3F U 2B' U' 3F' U 2B",
   "L2 3B L 2F' L' 3B' L 2F L",
   "L U 2F U' 3B' U 2F' U' 3B L'",
   "F' L' 3U L 2D' L' 3U' L 2D F",
   "U L 2B L' 3F' L 2B' L' 3F U'",
   "2F' L' 3B L 2F L' 3B' L",
   "U 2R U' 3L' U 2R' U' 3L",
   "F 2U L' 3D' L 2U' L' 3D L F'",
   "L' F 2D F' 3U' F 2D' F' 3U L",
   "F 3U L 2D' L' 3U' L 2D L' F'",
   "F 2R' F' 3L F 2R F' 3L'",
   "F U 2L' U' 3R U 2L U' 3R' F'",
   "F' 2U L' 3D' L 2U' L' 3D L F",
   "F' 2L F' 3R' F 2L' F' 3R F2",
   "U' 2L' U' 3R U 2L U' 3R' U2",
   "U L 2B L' 3F' L 2B' L' 3F U'",
   "L 3B L 2F' L' 3B' L 2F L2",
   "U2 2F U' 3B' U 2F' U' 3B U'"]

def words12to4Right : List String :=
  ["D' 2B' D' 3F D 2B D' 3F' D2",
   "D 2F D' 3B' D 2F' D' 3B",
   "B R' 3D' R 2U R' 3D R 2U' B'",
   "B' 3U' B 2D B' 3U B 2D'",
   "R' 2U R' 3D' R 2U' R' 3D R2",
   "B2 3R' B 2L B' 3R B 2L' B",
   "R' 2D B' 3U' B 2D' B' 3U B R",
   "B 2D B' 3U' B 2D' B' 3U",
   "D R 2B R' 3F' R 2B' R' 3F D'",
   "B 2L B' 3R' B 2L' B' 3R",
   "2R D' 3L' D 2R' D' 3L D",
   "B 3L B 2R' B' 3L' B 2R B2",
   "D2 2B' D' 3F D 2B D' 3F' D'",
   "R' 2B R' 3F' R 2B' R' 3F R2",
   "B' 2R' B' 3L B 2R B' 3L' B2",
   "2F D' 3B' D 2F' D' 3B D",
   "D' R 2B R' 3F' R 2B' R' 3F D",
   "R' 2D B' 3U' B 2D' B' 3U B R",
   "B2 3U' B 2D B' 3U B 2D' B",
   "B' 2U R' 3D' R 2U' R' 3D R B"]

def physical72Templates : List StageTemplate :=
  let packed24to12 := [
    unpackReferenceWord 8 0x328744c28744,
    unpackReferenceWord 10 0x48ea6b172a47152,
    unpackReferenceWord 9 0x1701ca5701393,
    unpackReferenceWord 9 0x3743ca7743395,
    unpackReferenceWord 12 0x997368a84c681845c2,
    unpackReferenceWord 9 0x42c4868bc4856,
    unpackReferenceWord 9 0x15827b838272a7,
    unpackReferenceWord 9 0x146c27e66c27c2,
    unpackReferenceWord 9 0x17369245c69b69,
    unpackReferenceWord 9 0x2a82466182d54,
    unpackReferenceWord 8 0x3490801092c,
    unpackReferenceWord 9 0x15467183d67aa7,
    unpackReferenceWord 9 0x14ce66423e6666,
    unpackReferenceWord 9 0x25d65601465613,
    unpackReferenceWord 8 0x9ad08d9890b1,
    unpackReferenceWord 9 0x3a83d67183455,
    unpackReferenceWord 9 0x168e81848e8aa8,
    unpackReferenceWord 10 0x563a06123a2a115,
    unpackReferenceWord 8 0xce82c43e8bc4,
    unpackReferenceWord 9 0x298691c5869ad7,
    unpackReferenceWord 9 0x25325741c25753,
    unpackReferenceWord 10 0x9e4200d24b00403,
    unpackReferenceWord 10 0x5e094a06096e057,
    unpackReferenceWord 9 0x26466602d66614,
    unpackReferenceWord 8 0x701c25701325,
    unpackReferenceWord 10 0xa00c64240364b44,
    unpackReferenceWord 9 0x2ac27a61c2794,
    unpackReferenceWord 9 0x16d68604468628,
    unpackReferenceWord 10 0xf098b08c9af0a7,
    unpackReferenceWord 8 0xca97053a9705,
    unpackReferenceWord 9 0x16018e56018d3,
    unpackReferenceWord 9 0x128a42008a4b24
  ]
  let packedLeft12to4 := [
    unpackReferenceWord 9 0x26c66242366b54,
    unpackReferenceWord 8 0x8f9ab0b3987,
    unpackReferenceWord 8 0x280ca4b803a4,
    unpackReferenceWord 9 0x1201d25b01413,
    unpackReferenceWord 10 0x95092c034908001,
    unpackReferenceWord 10 0x8b07096f04c966,
    unpackReferenceWord 10 0x90e96e07294a040,
    unpackReferenceWord 8 0x7494805096c,
    unpackReferenceWord 8 0x364b40c64240,
    unpackReferenceWord 10 0x981465a81d65182,
    unpackReferenceWord 10 0x4c9af0b098b0a5,
    unpackReferenceWord 10 0x9a52c1c25bc1302,
    unpackReferenceWord 8 0xc66242366b42,
    unpackReferenceWord 10 0x9b390700f92b002,
    unpackReferenceWord 10 0x81465a81d651a6,
    unpackReferenceWord 9 0x143e6ac2ce61e6,
    unpackReferenceWord 9 0x12ce41c03e4ae4,
    unpackReferenceWord 10 0x90e96e07294a040,
    unpackReferenceWord 9 0x13201d25b01401,
    unpackReferenceWord 9 0x24424b00d24212
  ]
  let packedRight12to4 := [
    unpackReferenceWord 9 0x17ca92853a9ba9,
    unpackReferenceWord 8 0x429b05d29205,
    unpackReferenceWord 10 0xa2a0d19c60f59c4,
    unpackReferenceWord 8 0xbc43282c4c28,
    unpackReferenceWord 9 0x15467a83d671a7,
    unpackReferenceWord 9 0x4ac43e81c4cd6,
    unpackReferenceWord 10 0xc4328bc4c282e7,
    unpackReferenceWord 8 0x328bc4c282c4,
    unpackReferenceWord 10 0xa4e9ee0f29ca0c5,
    unpackReferenceWord 8 0x3e8ac4ce81c4,
    unpackReferenceWord 8 0x14da6d171a49,
    unpackReferenceWord 9 0x16244c68b44344,
    unpackReferenceWord 9 0x29ca92853a9b97,
    unpackReferenceWord 9 0x153a7b83ca72a7,
    unpackReferenceWord 9 0x16c68244368b68,
    unpackReferenceWord 8 0x150a6c174a48,
    unpackReferenceWord 10 0x14e9ee0f29ca0e9,
    unpackReferenceWord 10 0xc4328bc4c282e7,
    unpackReferenceWord 9 0x4bc43282c4c16,
    unpackReferenceWord 10 0x103467a83d671a8
  ]
  stageTemplatesOfWords id #[0, 1, 2, 3, 4, 5] packed24to12 split24to12 ++
  stageTemplatesOfWords (Fin.castAdd 12) #[0, 1, 2, 3, 4, 5] packedLeft12to4 split12to4 ++
  stageTemplatesOfWords (Fin.natAdd 12) #[0, 1, 2, 3, 4, 5] packedRight12to4 split12to4

theorem physical72_length : physical72Templates.length = 72 := by decide

theorem physicalChecks_from_indices {templates : List StageTemplate}
    (h : ∀ i : Fin templates.length, let t := templates[i]
       t.check = true ∧ checkQuiet t.word = true ∧ t.word.length ≤ 40) :
    templates.all StageTemplate.check = true ∧
      templates.all (fun t => checkQuiet t.word) = true ∧
      templates.all (fun t => t.word.length ≤ 40) = true := by
  have ht (t : StageTemplate) (ht : t ∈ templates) :
      t.check = true ∧ checkQuiet t.word = true ∧ t.word.length ≤ 40 := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact h ⟨i, hi⟩
  exact ⟨List.all_eq_true.mpr (fun t hm => (ht t hm).1),
    List.all_eq_true.mpr (fun t hm => (ht t hm).2.1),
    List.all_eq_true.mpr (fun t hm => decide_eq_true (ht t hm).2.2)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem physical72_index_checks (i : Fin physical72Templates.length) :
    let t := physical72Templates[i]
    t.check = true ∧ checkQuiet t.word = true ∧ t.word.length ≤ 40 := by
  fin_cases i <;> decide +kernel

theorem physical72_checks :
    physical72Templates.all StageTemplate.check = true ∧
    physical72Templates.all (fun t => checkQuiet t.word) = true ∧
    physical72Templates.all (fun t => t.word.length ≤ 40) = true :=
  physicalChecks_from_indices physical72_index_checks

/-- Each uncorrected stage uses two slice turns at each interior depth. -/
theorem physical72_depthCharges (stage : StageTemplate) (hs : stage ∈ physical72Templates) :
    stage.word.countP (fun t => t.2.1.1 == 1) = 2 ∧
    stage.word.countP (fun t => t.2.1.1 == 2) = 2 := by
  have hc : physical72Templates.all (fun t =>
      (t.word.countP (fun u => u.2.1.1 == 1) = 2) ∧
      (t.word.countP (fun u => u.2.1.1 == 2) = 2)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc stage hs)

private theorem physical72_swaps : physical72Templates.map StageTemplate.swaps =
    split24to12 ++ split12to4.map (liftSwaps (Fin.castAdd 12)) ++
      split12to4.map (liftSwaps (Fin.natAdd 12)) := by decide

private theorem physical72_network :
    colorNetwork (physical72Templates.map StageTemplate.swaps) = permnet72 := by
  have append (a b : List (List (Fin 24 × Fin 24))) :
      colorNetwork (C := Color) (a ++ b) = colorNetwork a ++ colorNetwork b := List.map_append
  rw [physical72_swaps, append, append, colorNetwork_onLeft, colorNetwork_onRight]
  rfl

private theorem physical72_target : permnet72Target = orbitTarget := by
  funext i
  fin_cases i <;> rfl

def certified72 : CertifiedSchedule where
  templates := physical72Templates
  geometry := physical72_checks.1
  quiet := physical72_checks.2.1
  lengths := physical72_checks.2.2
  sorts q hq := by
    rw [physical72_network, ← physical72_target] at *
    exact permnet72_sorts q hq

/-- Every reachable even cube of sufficiently large side length admits a
solution in at most `(36 + ε) * n^2 / lg n` slice turns using permnet72. -/
theorem even_cube_upper_permnet72 (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (36 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) := by
  have h := certified72.upper ε hε
  simpa [certified72, physical72_length, show (72 : ℝ) / 2 = 36 by norm_num] using h

end Rubik.Cube
