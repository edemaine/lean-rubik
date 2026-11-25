module

public import Rubik.OddHTMKernelAPrefixRows
public import Rubik.OddHTMKernelAPrefixPointPart0
public import Rubik.OddHTMKernelAPrefixPointPart1
public import Rubik.OddHTMKernelAPrefixPointPart2
public import Rubik.OddHTMKernelAPrefixPointPart3
public import Rubik.OddHTMKernelAPrefixPointPart4
public import Rubik.OddHTMKernelAPrefixPointPart5
public import Rubik.OddHTMKernelAPrefixPointPart6
public import Rubik.OddHTMKernelAPrefixPointPart7
public import Rubik.OddHTMKernelAPrefixPointPart8
public import Rubik.OddHTMKernelAPrefixPointPart9
public import Rubik.OddHTMKernelAPrefixPointPart10
public import Rubik.OddHTMKernelAPrefixPointPart11
public import Rubik.OddHTMKernelAPrefixPointPart12
public import Rubik.OddHTMKernelAPrefixPointPart13
public import Rubik.OddHTMKernelAPrefixPointPart14
public import Rubik.OddHTMKernelAPrefixPointPart15
public import Rubik.OddHTMKernelAPrefixPointPart16
public import Rubik.OddHTMKernelAPrefixPointPart17
public import Rubik.OddHTMKernelAPrefixPointPart18
public import Rubik.OddHTMKernelAPrefixPointPart19
public import Rubik.OddHTMKernelAPrefixPointPart20
public import Rubik.OddHTMKernelAPrefixPointPart21
public import Rubik.OddHTMKernelAPrefixPointPart22
public import Rubik.OddHTMKernelAPrefixPointPart23
public import Rubik.OddHTMKernelAPrefixPointPart24
import Mathlib.Tactic

/-! Checked point witnesses used by the one-turn coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def aPrefixPointWords : List CosetSolutionWord :=
  aPrefixPointWordsPart0 ++
  aPrefixPointWordsPart1 ++
  aPrefixPointWordsPart2 ++
  aPrefixPointWordsPart3 ++
  aPrefixPointWordsPart4 ++
  aPrefixPointWordsPart5 ++
  aPrefixPointWordsPart6 ++
  aPrefixPointWordsPart7 ++
  aPrefixPointWordsPart8 ++
  aPrefixPointWordsPart9 ++
  aPrefixPointWordsPart10 ++
  aPrefixPointWordsPart11 ++
  aPrefixPointWordsPart12 ++
  aPrefixPointWordsPart13 ++
  aPrefixPointWordsPart14 ++
  aPrefixPointWordsPart15 ++
  aPrefixPointWordsPart16 ++
  aPrefixPointWordsPart17 ++
  aPrefixPointWordsPart18 ++
  aPrefixPointWordsPart19 ++
  aPrefixPointWordsPart20 ++
  aPrefixPointWordsPart21 ++
  aPrefixPointWordsPart22 ++
  aPrefixPointWordsPart23 ++
  aPrefixPointWordsPart24

theorem aPrefixPointWords_checked : aPrefixPointWords.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [aPrefixPointWords, List.all_append, Bool.and_self,
    aPrefixPointWordsPart0_checked,
    aPrefixPointWordsPart1_checked,
    aPrefixPointWordsPart2_checked,
    aPrefixPointWordsPart3_checked,
    aPrefixPointWordsPart4_checked,
    aPrefixPointWordsPart5_checked,
    aPrefixPointWordsPart6_checked,
    aPrefixPointWordsPart7_checked,
    aPrefixPointWordsPart8_checked,
    aPrefixPointWordsPart9_checked,
    aPrefixPointWordsPart10_checked,
    aPrefixPointWordsPart11_checked,
    aPrefixPointWordsPart12_checked,
    aPrefixPointWordsPart13_checked,
    aPrefixPointWordsPart14_checked,
    aPrefixPointWordsPart15_checked,
    aPrefixPointWordsPart16_checked,
    aPrefixPointWordsPart17_checked,
    aPrefixPointWordsPart18_checked,
    aPrefixPointWordsPart19_checked,
    aPrefixPointWordsPart20_checked,
    aPrefixPointWordsPart21_checked,
    aPrefixPointWordsPart22_checked,
    aPrefixPointWordsPart23_checked,
    aPrefixPointWordsPart24_checked]

def aPrefixPointWordRanges : List (Nat × Nat × List CosetSolutionWord) := [
  (2, 1388, aPrefixPointWordsPart0),
  (1388, 2472, aPrefixPointWordsPart1),
  (2472, 5171, aPrefixPointWordsPart2),
  (5171, 6607, aPrefixPointWordsPart3),
  (6607, 8399, aPrefixPointWordsPart4),
  (8399, 10927, aPrefixPointWordsPart5),
  (10927, 11532, aPrefixPointWordsPart6),
  (11532, 12332, aPrefixPointWordsPart7),
  (12332, 13714, aPrefixPointWordsPart8),
  (13714, 15140, aPrefixPointWordsPart9),
  (15140, 16080, aPrefixPointWordsPart10),
  (16080, 18468, aPrefixPointWordsPart11),
  (18479, 21856, aPrefixPointWordsPart12),
  (21856, 22917, aPrefixPointWordsPart13),
  (22917, 24028, aPrefixPointWordsPart14),
  (24028, 25988, aPrefixPointWordsPart15),
  (25988, 27980, aPrefixPointWordsPart16),
  (27980, 29834, aPrefixPointWordsPart17),
  (29850, 30572, aPrefixPointWordsPart18),
  (30572, 32472, aPrefixPointWordsPart19),
  (32472, 34800, aPrefixPointWordsPart20),
  (34800, 37208, aPrefixPointWordsPart21),
  (37208, 39268, aPrefixPointWordsPart22),
  (39273, 40163, aPrefixPointWordsPart23),
  (40163, 40163, aPrefixPointWordsPart24)
]

private theorem aPrefixPointWordRanges_words :
    (aPrefixPointWordRanges.flatMap fun (_, _, words) => words) = aPrefixPointWords := by
  simp only [aPrefixPointWordRanges, aPrefixPointWords, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- Only visit the batches whose stored corner range can contribute to this row. -/
def aPrefixPointWordsFor (c : Fin 40320) : List CosetSolutionWord :=
  aPrefixPointWordRanges.flatMap fun (lo, hi, words) =>
    if lo ≤ c.val ∧ c.val ≤ hi then words else []

private theorem aPrefixPointWordsFor_checked (c : Fin 40320) :
    (aPrefixPointWordsFor c).all (CosetSolutionWord.check [2] 17) = true := by
  apply List.all_eq_true.mpr
  intro w member
  obtain ⟨⟨lo, hi, words⟩, group, found⟩ := List.mem_flatMap.mp member
  change w ∈ (if lo ≤ c.val ∧ c.val ≤ hi then words else []) at found
  split at found
  · have earlier : w ∈ aPrefixPointWords := by
      rw [← aPrefixPointWordRanges_words]
      exact List.mem_flatMap.mpr ⟨(lo, hi, words), group, found⟩
    exact List.all_eq_true.mp aPrefixPointWords_checked w earlier
  · simp only [List.not_mem_nil] at found

private theorem aPrefixUndo_correct :
    eval action (([2] : List (Fin 18)).map turnAt) = (eval action (aPrefix.map turnAt))⁻¹ := by
  rw [← eval_undo action inverseTurn inverseTurn_action]
  rfl

theorem aPrefixPointRows_sound (c : Fin 40320) :
    CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (CosetSolutionWord.rows aPrefixPointWords c) :=
  CosetSolutionWord.rows_sound aPrefixUndo_correct aPrefixPointWords_checked c

theorem aPrefixPointRowsFor_sound (c : Fin 40320) :
    CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (CosetSolutionWord.rows (aPrefixPointWordsFor c) c) :=
  CosetSolutionWord.rows_sound aPrefixUndo_correct (aPrefixPointWordsFor_checked c) c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
