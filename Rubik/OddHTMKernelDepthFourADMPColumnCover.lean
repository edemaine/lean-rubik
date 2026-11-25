module

public import Rubik.OddHTMKernelDepthFourADMPColumnShifts
public import Rubik.OddHTMKernelDepthFourADMPCornerChecked
public import Rubik.OddHTMKernelDepthFourData
import Mathlib.Tactic

/-! Extend the shared subgroup columns over the ADMP coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

abbrev DepthFourADMPColumnBlock := Vector (List (CosetColumnSource 16)) 64

def depthFourADMPBlockCorner (b : Fin 84) (i : Fin 64) : Fin 40320 :=
  depthFourRowCorner (depthFourADMPRows (depthFourRowIndex b i))

def checkDepthFourADMPColumnBlock (prior : Fin 40320 → Nat) (b : Fin 84)
    (block : DepthFourADMPColumnBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := depthFourADMPBlockCorner b i
    checkCosetColumns depthFourADMPEntry depthFourADMPColumnShift prior c
      (depthFourADMPRowHoles c) block[i.val]

theorem checkDepthFourADMPColumnBlock_sound {prior : Fin 40320 → Nat} {b : Fin 84}
    {block : DepthFourADMPColumnBlock} (rows : ∀ c, RawColumnSound 16 c (prior c))
    (checked : checkDepthFourADMPColumnBlock prior b block = true) (i : Fin 64) :
    CosetRowSound (depthFourPosition depthFourADMPBase) 20 (depthFourADMPBlockCorner b i) physicalBits :=
  checkCosetColumns_sound depthFourADMPEntry_checked depthFourADMPEntry_budget depthFourADMPColumnShift_valid
    rows (depthFourADMPRepairRows_sound _) (List.all_eq_true.mp checked i (List.mem_finRange i))

theorem depthFourADMP_solved_of_column_blocks {prior : Fin 40320 → Nat}
    (rows : ∀ c, RawColumnSound 16 c (prior c)) (blocks : Fin 84 → DepthFourADMPColumnBlock)
    (checked : ∀ b, checkDepthFourADMPColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition depthFourADMPBase)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows depthFourADMPBase _ reachable phase
  apply checkDepthFourRoute_sound depthFourADMPAdjustment_correct _ depthFourADMPRouteBlocks_checked
  intro i
  let b : Fin 84 := ⟨i.val / 64, by have := i.isLt; omega⟩
  let j : Fin 64 := ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : depthFourRowIndex b j = i := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkDepthFourADMPColumnBlock_sound rows (checked b) j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
