module

public import Rubik.OddHTMKernelCosetColumnTransfer
public import Rubik.OddHTMKernelDepthFiveADMHQColumnShifts
public import Rubik.OddHTMKernelDepthFiveADPBQColumnShifts
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

def admhqToAdpbqEntries : Vector (Option (Fin 121)) 110 := #v[
  some 0, some 1, some 2, some 3, some 4, some 5, some 6, some 7, some 8, some 9,
  some 10, some 11, some 12, some 13, some 14, some 15, some 16, some 17, some 18, some 19,
  some 20, some 21, some 22, some 23, some 24, some 25, some 26, some 27, some 28, some 29,
  some 30, some 31, some 32, some 33, some 34, some 35, some 36, some 37, some 38, some 39,
  some 40, some 41, some 42, some 43, some 44, some 45, some 46, some 47, some 48, some 49,
  some 50, some 51, some 52, some 53, some 54, some 55, some 56, some 57, some 58, some 59,
  some 60, some 61, some 62, some 63, some 64, some 65, some 66, some 67, some 68, some 69,
  some 70, some 71, some 72, some 73, some 74, some 75, some 76, some 77, some 78, some 79,
  some 81, some 85, none, some 86, some 88, none, some 90, some 93, some 95, some 96,
  none, some 99, some 100, none, some 102, some 104, some 105, none, none, some 108,
  none, none, some 113, some 116, none, none, none, none, none, none
]

def admhqToAdpbqEntry (i : Fin 110) : Fin 121 := admhqToAdpbqEntries[i.val].getD 0

def admhqToAdpbqCompatible (i : Fin 110) : Bool := admhqToAdpbqEntries[i.val].isSome

theorem admhqToAdpbqEntry_eq (i : Fin 110) (compatible : admhqToAdpbqCompatible i = true) :
    depthFiveADPBQCornerImage (admhqToAdpbqEntry i) = depthFiveADMHQCornerImage i ∧
    depthFiveADPBQColumnShift (admhqToAdpbqEntry i) = depthFiveADMHQColumnShift i ∧
    depthFiveADPBQRadius (admhqToAdpbqEntry i) = depthFiveADMHQRadius i := by
  fin_cases i
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 82 = true at compatible
    have absent : admhqToAdpbqCompatible 82 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 85 = true at compatible
    have absent : admhqToAdpbqCompatible 85 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 90 = true at compatible
    have absent : admhqToAdpbqCompatible 90 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 93 = true at compatible
    have absent : admhqToAdpbqCompatible 93 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 97 = true at compatible
    have absent : admhqToAdpbqCompatible 97 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 98 = true at compatible
    have absent : admhqToAdpbqCompatible 98 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 100 = true at compatible
    have absent : admhqToAdpbqCompatible 100 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 101 = true at compatible
    have absent : admhqToAdpbqCompatible 101 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · change admhqToAdpbqCompatible 104 = true at compatible
    have absent : admhqToAdpbqCompatible 104 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 105 = true at compatible
    have absent : admhqToAdpbqCompatible 105 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 106 = true at compatible
    have absent : admhqToAdpbqCompatible 106 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 107 = true at compatible
    have absent : admhqToAdpbqCompatible 107 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 108 = true at compatible
    have absent : admhqToAdpbqCompatible 108 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible
  · change admhqToAdpbqCompatible 109 = true at compatible
    have absent : admhqToAdpbqCompatible 109 = false := by decide +kernel
    simp only [absent, Bool.false_eq_true] at compatible

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
