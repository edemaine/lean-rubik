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

theorem aPrefixPointRows_sound (c : Fin 40320) :
    CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (CosetSolutionWord.rows aPrefixPointWords c) := by
  have eq : eval action (([2] : List (Fin 18)).map turnAt) = (eval action (aPrefix.map turnAt))⁻¹ := by
    rw [← eval_undo action inverseTurn inverseTurn_action]
    rfl
  exact CosetSolutionWord.rows_sound eq aPrefixPointWords_checked c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
