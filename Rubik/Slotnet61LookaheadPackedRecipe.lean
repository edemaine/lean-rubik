module

public import Rubik.Slotnet61LookaheadPrefixWindows

/-! Decode the prefix recipe stored in each certificate row. The prefix
checker validates the decoded routes and tallies. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

def readRecipeField (data offset width : Nat) : Nat :=
  (data >>> offset) % 2 ^ width

def decodePrefixProposal (data : Nat) : PrefixProposal × Nat :=
  let split := readRecipeField data 0 24
  let finish := (List.range 7).map fun i => readRecipeField data (24 + 70 * i) 70
  let length := readRecipeField data 514 4
  let swaps := (List.range length).map fun i =>
    let offset := 518 + 8 * i
    (Fin.ofNat 16 (readRecipeField data offset 4),
      Fin.ofNat 16 (readRecipeField data (offset + 4) 4))
  (⟨split, finish, swaps⟩, readRecipeField data 638 32)

def emptyPrefixScorer : ScoredPrefix := ⟨[], 0, []⟩

def emptyPrefixPalettes : List Nat := [2 ^ paletteSize - 1]

theorem emptyPrefixPaletteCheck :
    emptyPrefixScorer.paletteCacheCheck emptyPrefixPalettes = true := by decide +kernel

/-- The header records the two list lengths. Fixed-width proposal and palette
fields follow the packed class indices. -/
def PrefixRecipe.decode (data : Nat) : PrefixRecipe :=
  let routes := readRecipeField data 0 4
  let groups := readRecipeField data 4 7
  let classes := readRecipeField data 11 490
  let proposals := (List.range routes).map fun i =>
    decodePrefixProposal (readRecipeField data (501 + 670 * i) 670)
  let palettes := (List.range groups).map fun i => readRecipeField data (5861 + 78 * i) 70
  let penalties := (List.range groups).map fun i => readRecipeField data (5931 + 78 * i) 8
  let scored : ScoredPrefix := ⟨proposals, classes, penalties⟩
  if h : scored.paletteCacheCheck palettes = true then
    ⟨scored, palettes, h⟩
  else
    ⟨emptyPrefixScorer, emptyPrefixPalettes, emptyPrefixPaletteCheck⟩

end Rubik.Cube.Slotnet61.Lookahead
