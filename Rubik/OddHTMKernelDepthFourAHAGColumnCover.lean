module

public import Rubik.OddHTMKernelCosetRecordedColumns
public import Rubik.OddHTMKernelDepthFourAHAGCanonical
public import Rubik.OddHTMKernelDepthFourAHAGColumnRepairs
public import Rubik.OddHTMKernelDepthFourAHAGColumnShifts
public import Rubik.OddHTMKernelDepthFourAHAGRows

/-! The ten AHAG cosets share their outer-edge column and repair certificates. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

abbrev AHAGColumnBlock := Vector (List (CosetColumnSource 4)) 64

def checkAHAGColumnBlock (prior : Fin 40320 → Nat) (b : Fin 630) (block : AHAGColumnBlock) : Bool :=
  (List.finRange 64).all fun j =>
    let c := depthFourAHAGCorner b j
    checkCosetColumnsRecorded depthFourAHAGEntryImages depthFourAHAGColumnShift prior c
      (depthFourAHAGColumnHoles c) block[j.val]

theorem checkAHAGColumnBlock_sound (i : Fin 10) {prior : Fin 40320 → Nat} {b : Fin 630}
    {block : AHAGColumnBlock} (rows : ∀ c, RawColumnSound 16 c (prior c))
    (checked : checkAHAGColumnBlock prior b block = true) (j : Fin 64) :
    let c := depthFourAHAGCorner b j
    CosetRowSound (depthFourPosition (depthFourAHAGCase i).base) 20 c physicalBits := by
  dsimp only
  have check := List.all_eq_true.mp checked j (List.mem_finRange j)
  exact checkCosetColumns_sound (depthFourAHAGEntry_checked i)
    (fun entry => (depthFourAHAGEntry_length i entry).symm ▸ (by decide : 4 + 16 ≤ 20))
    depthFourAHAGColumnShift_valid rows (depthFourAHAGColumnHoles_sound i _)
    (checkCosetColumns_of_recorded depthFourAHAGEntryImages_correct check)

theorem depthFourAHAG_solved_of_column_blocks (i : Fin 10) {prior : Fin 40320 → Nat}
    (rows : ∀ c, RawColumnSound 16 c (prior c)) (blocks : Fin 630 → AHAGColumnBlock)
    (checked : ∀ b, checkAHAGColumnBlock prior b (blocks b) = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup)
    (phase : phaseOne g = phaseOne (depthFourPosition (depthFourAHAGCase i).base)) : SolvedBy 20 g := by
  apply solvedBy_of_full_coset_rows (depthFourAHAGCase i).base _ reachable phase
  intro c
  let b : Fin 630 := ⟨c.val / 64, by have := c.isLt; omega⟩
  let j : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  have address : depthFourAHAGCorner b j = c := Fin.ext (Nat.div_add_mod _ _)
  rw [← address]
  exact checkAHAGColumnBlock_sound i rows (checked b) j

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
