module

public import Rubik.OddHTMKernelDepthFourADMColumnShifts
public import Rubik.OddHTMKernelDepthFourSharedRows
import Mathlib.Tactic

/-! The ADM cosets use the same subgroup columns for every last turn. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

abbrev ADMColumnBlock := Vector (List (CosetColumnSource 8)) 64

def checkADMColumnBlock (holes : Fin 40320 → List (Fin 40320)) (prior : Fin 40320 → Nat)
    (b : Fin 630) (block : ADMColumnBlock) : Bool :=
  (List.finRange 64).all fun i =>
    let c := depthFourADMACorner b i
    checkCosetColumns depthFourADMAEntry depthFourADMColumnShift prior c (holes c) block[i.val]

private theorem depthFourADMColumnBudget (i : Fin 8) : (depthFourADMAEntry i).moves.length + 16 ≤ 20 := by
  fin_cases i <;> decide +kernel

theorem checkADMColumnBlock_sound (last : Fin 18)
    {holes : Fin 40320 → List (Fin 40320)} {prior : Fin 40320 → Nat}
    {b : Fin 630} {block : ADMColumnBlock} (rows : ∀ c, RawColumnSound 16 c (prior c))
    (repaired : ∀ c, CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 c
      (rawColumnHoleBits c (holes c)))
    (checked : checkADMColumnBlock holes prior b block = true) (i : Fin 64) :
    CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 (depthFourADMACorner b i) physicalBits :=
  checkCosetColumns_sound_of_hits (depthFourADM_entry_hit last) depthFourADMColumnBudget
    depthFourADMColumnShift_valid rows (repaired _) (List.all_eq_true.mp checked i (List.mem_finRange i))

theorem depthFourADM_solved_of_column_blocks (last : Fin 18)
    {holes : Fin 40320 → List (Fin 40320)} {prior : Fin 40320 → Nat}
    (rows : ∀ c, RawColumnSound 16 c (prior c))
    (repaired : ∀ c, CosetRowSound (eval action ((depthFourADMWord last).map turnAt)) 20 c
      (rawColumnHoleBits c (holes c)))
    (blocks : Fin 630 → ADMColumnBlock) (checked : ∀ b, checkADMColumnBlock holes prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (eval action ((depthFourADMWord last).map turnAt))) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows (depthFourADMWord last) _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : depthFourADMACorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkADMColumnBlock_sound last rows repaired (checked b) j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
