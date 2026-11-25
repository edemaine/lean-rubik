module

public import Rubik.OddHTMKernelDepthFiveMDMLMRepairs
public import Rubik.OddHTMKernelCosetColumnSources
import Mathlib.Tactic

/-! Combine the eight MDMLM entries with the saved subgroup columns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

abbrev MDMLMColumnSource := CosetColumnSource 8

def MDMLMColumnSource.check (source : MDMLMColumnSource) (corner : Fin 40320) : Bool :=
  CosetColumnSource.check depthFiveMDMLMEntry source corner

def MDMLMColumnSource.pull (source : MDMLMColumnSource) (route : Fin 8 → RawColumnRoute)
    (prior : Fin 40320 → Nat) : Nat :=
  CosetColumnSource.pull source route prior

private theorem mdmlmColumnBudget (i : Fin 8) : (depthFiveMDMLMEntry i).moves.length + 15 ≤ 20 := by
  rw [depthFiveMDMLMEntry_length]

theorem MDMLMColumnSource.sound {route : Fin 8 → RawColumnRoute} {prior : Fin 40320 → Nat}
    {source : MDMLMColumnSource} {corner : Fin 40320}
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMDMLMEntry j).shift)))
    (sound : ∀ c, RawColumnSound 15 c (prior c)) (checked : source.check corner = true) :
    RawCosetColumnSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 corner (source.pull route prior) :=
  CosetColumnSource.sound (depthFiveMDMLMEntry_checked source.entry) (mdmlmColumnBudget source.entry)
    (move source.entry) sound checked

def mdmlmColumnUnion (route : Fin 8 → RawColumnRoute) (prior : Fin 40320 → Nat) :
    List MDMLMColumnSource → Nat :=
  cosetColumnUnion route prior

theorem mdmlmColumnUnion_sound {route : Fin 8 → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List MDMLMColumnSource} {corner : Fin 40320}
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMDMLMEntry j).shift)))
    (sound : ∀ c, RawColumnSound 15 c (prior c)) (checked : sources.all (fun s => s.check corner) = true) :
    RawCosetColumnSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 corner
      (mdmlmColumnUnion route prior sources) :=
  cosetColumnUnion_sound depthFiveMDMLMEntry_checked mdmlmColumnBudget move sound checked

def checkMDMLMColumns (route : Fin 8 → RawColumnRoute) (prior : Fin 40320 → Nat)
    (corner : Fin 40320) (sources : List MDMLMColumnSource) : Bool :=
  checkCosetColumns depthFiveMDMLMEntry route prior corner (depthFiveMDMLMRowHoles corner) sources

theorem checkMDMLMColumns_sound {route : Fin 8 → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List MDMLMColumnSource} {corner : Fin 40320}
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMDMLMEntry j).shift)))
    (sound : ∀ c, RawColumnSound 15 c (prior c))
    (checked : checkMDMLMColumns route prior corner sources = true) :
    CosetRowSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 corner physicalBits :=
  checkCosetColumns_sound depthFiveMDMLMEntry_checked mdmlmColumnBudget move sound
    (depthFiveMDMLMRepairRows_sound corner) checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
