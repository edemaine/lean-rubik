module

public import Rubik.OddHTMKernelDepthFiveMDMLMRepairs
public import Rubik.OddHTMRoutedPhaseRawOrbitReplay
import Mathlib.Tactic

/-! Combine the eight MDMLM entries with the saved subgroup columns. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate PairedPhaseTwo

set_option maxRecDepth 8192

structure MDMLMColumnSource where
  entry : Fin 8
  mappedCorner : Fin 40320
  axis : Fin 16
  invert : Bool
  anchor : Fin 40320

def MDMLMColumnSource.check (source : MDMLMColumnSource) (corner : Fin 40320) : Bool :=
  (routedCornerImage (depthFiveMDMLMEntry source.entry).shift corner == source.mappedCorner) &&
    checkOrbitCorner source.axis source.invert source.mappedCorner source.anchor

def MDMLMColumnSource.pull (source : MDMLMColumnSource) (route : Fin 8 → RawColumnRoute)
    (prior : Fin 40320 → Nat) : Nat :=
  (route source.entry).apply ((phaseRawOrbitRoute source.axis source.invert).apply (prior source.anchor))

theorem MDMLMColumnSource.sound {route : Fin 8 → RawColumnRoute} {prior : Fin 40320 → Nat}
    {source : MDMLMColumnSource} {corner : Fin 40320}
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMDMLMEntry j).shift)))
    (sound : ∀ c, RawColumnSound 15 c (prior c)) (checked : source.check corner = true) :
    RawCosetColumnSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 corner (source.pull route prior) := by
  obtain ⟨entry, orbit⟩ := Bool.and_eq_true_iff.mp checked
  have anchor := checkOrbitCorner_sound orbit
  have row : RawColumnSound 15 (orbitCornerPull source.axis source.invert source.mappedCorner)
      (prior source.anchor) := by
    rw [anchor]
    exact sound source.anchor
  have translated := row.orbit (phaseRawOrbitRoute_valid source.axis source.invert)
  have mapped : (step (routedPhaseWord (depthFiveMDMLMEntry source.entry).shift) (corner, 0, 0)).1 =
      source.mappedCorner := by
    rw [← routedCornerImage_correct]
    exact beq_iff_eq.mp entry
  have sourceRow : RawColumnSound 15
      (step (routedPhaseWord (depthFiveMDMLMEntry source.entry).shift) (corner, 0, 0)).1
      ((phaseRawOrbitRoute source.axis source.invert).apply (prior source.anchor)) := by
    rw [mapped]
    exact translated
  have proved := RawColumnSound.translate (CosetEntryWord.hit (depthFiveMDMLMEntry_checked source.entry))
    (move source.entry) sourceRow
  rw [depthFiveMDMLMEntry_length source.entry] at proved
  exact proved

def mdmlmColumnUnion (route : Fin 8 → RawColumnRoute) (prior : Fin 40320 → Nat) :
    List MDMLMColumnSource → Nat
  | [] => 0
  | s :: rest => s.pull route prior ||| mdmlmColumnUnion route prior rest

theorem mdmlmColumnUnion_sound {route : Fin 8 → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List MDMLMColumnSource} {corner : Fin 40320}
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMDMLMEntry j).shift)))
    (sound : ∀ c, RawColumnSound 15 c (prior c)) (checked : sources.all (fun s => s.check corner) = true) :
    RawCosetColumnSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 corner
      (mdmlmColumnUnion route prior sources) := by
  induction sources with
  | nil =>
    intro g _ marked
    simp [mdmlmColumnUnion] at marked
  | cons source rest ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp checked
    exact (MDMLMColumnSource.sound move sound one).or (ih rest)

def checkMDMLMColumns (route : Fin 8 → RawColumnRoute) (prior : Fin 40320 → Nat)
    (corner : Fin 40320) (sources : List MDMLMColumnSource) : Bool :=
  sources.all (fun s => s.check corner) &&
    (sources.any (fun source => prior source.anchor == rawFullColumns) ||
      ((mdmlmColumnUnion route prior sources ||| rawColumnHoleMask (depthFiveMDMLMRowHoles corner)) == rawFullColumns))

theorem checkMDMLMColumns_sound {route : Fin 8 → RawColumnRoute} {prior : Fin 40320 → Nat}
    {sources : List MDMLMColumnSource} {corner : Fin 40320}
    (move : ∀ j, (route j).Valid (rawEdgeMul (routedPhaseWord (depthFiveMDMLMEntry j).shift)))
    (sound : ∀ c, RawColumnSound 15 c (prior c))
    (checked : checkMDMLMColumns route prior corner sources = true) :
    CosetRowSound (eval action (depthFiveMDMLMBase.map turnAt)) 20 corner physicalBits := by
  obtain ⟨sources, cover⟩ := Bool.and_eq_true_iff.mp checked
  rcases Bool.or_eq_true_iff.mp cover with full | combined
  · obtain ⟨s, used, allColumns⟩ := List.any_eq_true.mp full
    have ready := MDMLMColumnSource.sound move sound (List.all_eq_true.mp sources s used)
    intro g hc _
    apply ready g hc
    change (s.pull route prior).testBit (rawEdgeRank g).val = true
    unfold MDMLMColumnSource.pull
    rw [(route s.entry).apply_testBit (move s.entry),
      (phaseRawOrbitRoute s.axis s.invert).apply_testBit (phaseRawOrbitRoute_valid s.axis s.invert),
      beq_iff_eq.mp allColumns, rawFullColumns, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Fin.isLt _)
  · exact (mdmlmColumnUnion_sound move sound sources).with_holes (depthFiveMDMLMRepairRows_sound corner)
      (beq_iff_eq.mp combined)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
