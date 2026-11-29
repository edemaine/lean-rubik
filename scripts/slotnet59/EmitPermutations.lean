import Rubik.Slotnet59First

open Rubik.Cube.Slotnet59

def main : IO Unit := do
  for stage in firstStages do
    for b in [false, true] do
      IO.println (String.intercalate " " ((List.finRange 24).map fun i => toString (stage.wirePerm b i).val))
