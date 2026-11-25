module

public import Rubik.OddHTMKernelDepthFourColumnShifts
public import Rubik.OddHTMKernelDepthFourChecked
import Mathlib.Tactic

/-! Verify the four-turn coset using the same subgroup columns as the
seventeen-turn bound. The checked coset symmetries extend the representative rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 8192

abbrev DepthFourColumnBlock := Vector (List (CosetColumnSource 16)) 64

def checkDepthFourColumnBlock (prior : Fin 40320 → Nat) (b : Fin 84)
    (block : DepthFourColumnBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := depthFourRowCorner (depthFourDirectRow (depthFourRowIndex b i))
    checkCosetColumns depthFourEntry depthFourColumnShift prior c [] block[i.val]

private theorem depthFourEntryColumnBudget (i : Fin 16) :
    (depthFourEntry i).moves.length + 16 ≤ 20 := by
  fin_cases i <;> decide +kernel

theorem checkDepthFourColumnBlock_sound {prior : Fin 40320 → Nat} {b : Fin 84}
    {block : DepthFourColumnBlock} (rows : ∀ c, RawColumnSound 16 c (prior c))
    (checked : checkDepthFourColumnBlock prior b block = true) (i : Fin 64) :
    CosetRowSound (depthFourPosition depthFourBase) 20
      (depthFourRowCorner (depthFourDirectRow (depthFourRowIndex b i))) physicalBits := by
  apply checkCosetColumns_sound (holes := []) depthFourEntries_checked depthFourEntryColumnBudget
    depthFourColumnShift_valid rows
  · intro _ _ absent
    simp [rawColumnHoleBits, rowBits] at absent
  · exact List.all_eq_true.mp checked i (List.mem_finRange i)

theorem depthFourCoset_solved_of_column_blocks {prior : Fin 40320 → Nat}
    (rows : ∀ c, RawColumnSound 16 c (prior c)) (blocks : Fin 84 → DepthFourColumnBlock)
    (checked : ∀ b, checkDepthFourColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFourBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFourBase _ reachable phase
  apply checkDepthFourRoute_sound depthFourAdjustment_correct _ depthFourRouteBlocks_checked
  intro i
  let b : Fin 84 := ⟨i.val / 64, by have := i.isLt; omega⟩
  let j : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : depthFourRowIndex b j = i := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkDepthFourColumnBlock_sound rows (checked b) j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
