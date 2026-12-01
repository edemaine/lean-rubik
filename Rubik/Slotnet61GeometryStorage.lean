module

public import Rubik.Slotnet61CoreInput
public import Rubik.Slotnet61GridShape
public import Rubik.Slotnet61CacheSetup
import Mathlib.Tactic

/-! Separate the input tables, setup work space, and generated geometry. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

def rankOrderBase (l : Layout) : ℕ := l.repairTable + RepairRAM.templateWords
def padTagsBase (l : Layout) : ℕ := rankOrderBase l + letters
def shapeBase (l : Layout) : ℕ := padTagsBase l + 61
def weightBase (l : Layout) : ℕ := shapeBase l + 427 * (l.side + 1)
def incidenceBase (l : Layout) : ℕ := l.grid.masks

theorem shapeEnd_le_weightBase (l : Layout) :
    shapeBase l + 7 * GridShape.size l.side l.width ≤ weightBase l := by
  have hw := Nat.div_le_self l.side l.width
  unfold weightBase GridShape.size
  omega

theorem weightEnd_eq_selector {m d raw floor : ℕ} (hd : d ≤ m) :
    let l := allocate m d raw floor hd
    weightBase l + 122 * (m + 1) + 2 = l.selectorDesc := by
  intro l
  change l.repairTable + RepairRAM.templateWords + letters + 61 + 427 * (m + 1) + 122 * (m + 1) + 2 =
    l.repairTable + RepairRAM.templateWords + setupScratchWords m
  unfold setupScratchWords
  ring

theorem incidenceEnd_le_offsets {m d raw floor : ℕ} (hd : d ≤ m) (hm : 88 ≤ m + 1) :
    let l := allocate m d raw floor hd
    incidenceBase l + 88 * m ≤ l.repairOffsets := by
  intro l
  change l.grid.masks + 88 * m ≤ l.grid.masks + (m + 1) * m
  exact Nat.add_le_add_left (Nat.mul_le_mul_right m hm) _

theorem headerEnd_le_incidence {m d raw floor : ℕ} (hd : d ≤ m) :
    let l := allocate m d raw floor hd
    l.origin + 3 * m ≤ incidenceBase l := by
  intro l
  change l.origin + 3 * m ≤ DepthPass.wordLimit l.origin m
  unfold DepthPass.wordLimit termStart selectorStart cacheStart
  omega

theorem cacheEnd_le_incidence {m d raw floor : ℕ} (hd : d ≤ m) :
    let l := allocate m d raw floor hd
    cacheStart l.origin m + 61 * DenseCacheSetup.length m ≤ incidenceBase l := by
  intro l
  change cacheStart l.origin m + 61 * DenseCacheSetup.length m ≤ DepthPass.wordLimit l.origin m
  calc
    _ = selectorStart l.origin m := by unfold DenseCacheSetup.length selectorStart; ring
    _ ≤ _ := by unfold DepthPass.wordLimit termStart; omega

theorem repairCapacityEnd {m d raw floor : ℕ} (hd : d ≤ m) :
    let l := allocate m d raw floor hd
    l.repairDesc + 7 * (m * m) = l.origin := by
  intro l
  change l.repairDesc + 7 * (m * m) = l.repairDesc + (m * m) * 7
  rw [Nat.mul_comm 7]

end Rubik.Cube.Slotnet61.CoreRAM
