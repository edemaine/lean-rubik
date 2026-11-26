module

public import Rubik.OddHTMRoutedPhase18Seeds
public import Rubik.OddHTMKernelRawCosetColumnCover
import Mathlib.Tactic

/-! The checked seed paths for the eighteen-turn bound also certify their
individual costs. Reuse the shorter paths in the seventeen-turn cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def phase18PathCost (i : Fin 1672) : Nat :=
  (phase18Seed (phase18PathSeed i)).1 + (phase18Path i).length

theorem phase18Path_sound_at_cost (seeds : Phase18SeedsSound) (i : Fin 1672)
    (checked : checkPhase18Path i = true) :
    RowSound (phase18PathCost i) (phase18PathCorner i) physicalBits :=
  RowSound.full_corner_steps (seeds (phase18PathSeed i)) _
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp checked).1)

def phase18SavedBlock (b : Fin 80) : Nat :=
  (#v[
    phase18Block0, phase18Block1, phase18Block2, phase18Block3, phase18Block4, phase18Block5, phase18Block6, phase18Block7,
    phase18Block8, phase18Block9, phase18Block10, phase18Block11, phase18Block12, phase18Block13, phase18Block14, phase18Block15,
    phase18Block16, phase18Block17, phase18Block18, phase18Block19, phase18Block20, phase18Block21, phase18Block22, phase18Block23,
    phase18Block24, phase18Block25, phase18Block26, phase18Block27, phase18Block28, phase18Block29, phase18Block30, phase18Block31,
    phase18Block32, phase18Block33, phase18Block34, phase18Block35, phase18Block36, phase18Block37, phase18Block38, phase18Block39,
    phase18Block40, phase18Block41, phase18Block42, phase18Block43, phase18Block44, phase18Block45, phase18Block46, phase18Block47,
    phase18Block48, phase18Block49, phase18Block50, phase18Block51, phase18Block52, phase18Block53, phase18Block54, phase18Block55,
    phase18Block56, phase18Block57, phase18Block58, phase18Block59, phase18Block60, phase18Block61, phase18Block62, phase18Block63,
    phase18Block64, phase18Block65, phase18Block66, phase18Block67, phase18Block68, phase18Block69, phase18Block70, phase18Block71,
    phase18Block72, phase18Block73, phase18Block74, phase18Block75, phase18Block76, phase18Block77, phase18Block78, phase18Block79
  ])[b.val]

private theorem phase18SavedBlock_checked (b : Fin 80) :
    checkPhase18Block b (phase18SavedBlock b) = true := by
  fin_cases b
  · exact phase18Block0_checked
  · exact phase18Block1_checked
  · exact phase18Block2_checked
  · exact phase18Block3_checked
  · exact phase18Block4_checked
  · exact phase18Block5_checked
  · exact phase18Block6_checked
  · exact phase18Block7_checked
  · exact phase18Block8_checked
  · exact phase18Block9_checked
  · exact phase18Block10_checked
  · exact phase18Block11_checked
  · exact phase18Block12_checked
  · exact phase18Block13_checked
  · exact phase18Block14_checked
  · exact phase18Block15_checked
  · exact phase18Block16_checked
  · exact phase18Block17_checked
  · exact phase18Block18_checked
  · exact phase18Block19_checked
  · exact phase18Block20_checked
  · exact phase18Block21_checked
  · exact phase18Block22_checked
  · exact phase18Block23_checked
  · exact phase18Block24_checked
  · exact phase18Block25_checked
  · exact phase18Block26_checked
  · exact phase18Block27_checked
  · exact phase18Block28_checked
  · exact phase18Block29_checked
  · exact phase18Block30_checked
  · exact phase18Block31_checked
  · exact phase18Block32_checked
  · exact phase18Block33_checked
  · exact phase18Block34_checked
  · exact phase18Block35_checked
  · exact phase18Block36_checked
  · exact phase18Block37_checked
  · exact phase18Block38_checked
  · exact phase18Block39_checked
  · exact phase18Block40_checked
  · exact phase18Block41_checked
  · exact phase18Block42_checked
  · exact phase18Block43_checked
  · exact phase18Block44_checked
  · exact phase18Block45_checked
  · exact phase18Block46_checked
  · exact phase18Block47_checked
  · exact phase18Block48_checked
  · exact phase18Block49_checked
  · exact phase18Block50_checked
  · exact phase18Block51_checked
  · exact phase18Block52_checked
  · exact phase18Block53_checked
  · exact phase18Block54_checked
  · exact phase18Block55_checked
  · exact phase18Block56_checked
  · exact phase18Block57_checked
  · exact phase18Block58_checked
  · exact phase18Block59_checked
  · exact phase18Block60_checked
  · exact phase18Block61_checked
  · exact phase18Block62_checked
  · exact phase18Block63_checked
  · exact phase18Block64_checked
  · exact phase18Block65_checked
  · exact phase18Block66_checked
  · exact phase18Block67_checked
  · exact phase18Block68_checked
  · exact phase18Block69_checked
  · exact phase18Block70_checked
  · exact phase18Block71_checked
  · exact phase18Block72_checked
  · exact phase18Block73_checked
  · exact phase18Block74_checked
  · exact phase18Block75_checked
  · exact phase18Block76_checked
  · exact phase18Block77_checked
  · exact phase18Block78_checked
  · exact phase18Block79_checked
def phase18BlockOf (c : Fin 40320) : Fin 80 :=
  ⟨c.val / 504, by have := c.isLt; omega⟩

def phase18SlotOf (c : Fin 40320) : Fin 504 :=
  ⟨c.val % 504, Nat.mod_lt _ (by decide)⟩

def phase18SavedRowCost (c : Fin 40320) : Nat :=
  phase18PathCost (phase18BlockPath (phase18SavedBlock (phase18BlockOf c)) (phase18SlotOf c))

theorem phase18SavedRow_sound (c : Fin 40320) :
    RowSound (phase18SavedRowCost c) c physicalBits := by
  let b := phase18BlockOf c
  let j := phase18SlotOf c
  let data := phase18SavedBlock b
  let path := phase18BlockPath data j
  have addr : phase18BlockCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  have geometry := List.all_eq_true.mp (phase18SavedBlock_checked b) j (List.mem_finRange j)
  have covered : RowSound (phase18SavedRowCost c) (phase18BlockCorner b j) physicalBits := by
    apply RowSound.full_orbit (phase18BlockAxial data j) (phase18BlockInverse data j)
    rw [checkOrbitCorner_sound geometry]
    exact phase18Path_sound_at_cost phase18Seeds_sound path
      (phase18Paths_of_blocks phase18PathBlocks_checked path)
  exact addr ▸ covered

def addPhase17SeedColumns (fallback : Fin 40320 → Nat) (c : Fin 40320) : Nat :=
  if phase18SavedRowCost c ≤ 17 then rawFullColumns else fallback c

theorem addPhase17SeedColumns_sound {fallback : Fin 40320 → Nat}
    (proved : ∀ c, RawColumnSound 17 c (fallback c)) (c : Fin 40320) :
    RawColumnSound 17 c (addPhase17SeedColumns fallback c) := by
  unfold addPhase17SeedColumns
  split
  · next cost =>
    intro g corner _
    exact ((phase18SavedRow_sound c).mono cost) g corner (physicalBits_marked _ _)
  · exact proved c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
