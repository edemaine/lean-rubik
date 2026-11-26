module

public import Rubik.OddHTMKernelDepthSixADMPADAxialRepresentativeData
public import Rubik.OddHTMKernelDepthSixADMPADEntries
public import Rubik.OddHTMKernelDepthSixADMPADRepairs
public import Rubik.OddHTMKernelPackedCosetColumns
public import Rubik.OddHTMRoutedMDMLMLayer14
public import Rubik.OddHTMRoutedPhaseRawFastRoute
import Mathlib.Tactic

/-! Replay the ADMPAD cover on the certified representative rows. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo WordCertificate

set_option maxRecDepth 8192

def depthSixADMPADPrior (j : Fin 305) (c : Fin 40320) : Nat :=
  if depthSixADMPADRadius j = 14 then (mdmlmPhaseLayer14 c).1 else (mdmlmPhaseLayer13 c).1

theorem depthSixADMPADPrior_sound (j : Fin 305) (c : Fin 40320) :
    RawColumnSound (depthSixADMPADRadius j) c (depthSixADMPADPrior j c) := by
  rcases depthSixADMPADRadius_cases j with radius | radius
  · simpa only [depthSixADMPADPrior, radius, ite_true] using (mdmlmPhaseLayer14_sound c).1
  · simpa only [depthSixADMPADPrior, radius, show (13 : Nat) ≠ 14 by decide, ite_false] using
      (mdmlmPhaseLayer13_sound c).1

/-- A saved row stores consecutive 46-bit source records. -/
structure ADMPADRowPacket where
  count : Nat
  payload : Nat

def ADMPADRowPacket.sources (packet : ADMPADRowPacket) : List (CosetColumnSource 305) :=
  (List.range packet.count).map fun i =>
    let record := packet.payload >>> (46 * i)
    ⟨Fin.ofNat 305 (record &&& 511), Fin.ofNat 40320 ((record >>> 9) &&& 65535),
      Fin.ofNat 16 (record >>> 25), record.testBit 29, Fin.ofNat 40320 ((record >>> 30) &&& 65535)⟩

def admpadFastColumnUnion : List (CosetColumnSource 305) → Nat
  | [] => 0
  | source :: rest =>
    let orbit := phaseFusedOrbitRoute source.axis source.invert
    (depthSixADMPADColumnShift source.entry).applyFast
      (orbit.applyFast (depthSixADMPADPrior source.entry source.anchor)) ||| admpadFastColumnUnion rest

private theorem admpadFastColumnUnion_eq (sources : List (CosetColumnSource 305)) :
    admpadFastColumnUnion sources = cosetColumnUnionAt depthSixADMPADColumnShift depthSixADMPADPrior sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [admpadFastColumnUnion, cosetColumnUnionAt, CosetColumnSource.pullFused, ih,
      RawColumnRoute.applyFast_eq (depthSixADMPADColumnShift_valid _),
      RawColumnRoute.applyFast_eq (phaseFusedOrbitRoute_valid _ _)]

def checkADMPADRow (corner : Fin 40320) (packet : ADMPADRowPacket) : Bool :=
  let sources := packet.sources
  sources.all (fun source => source.checkPacked recordedCornerRankTable depthSixADMPADEntryCorners corner) &&
    ((admpadFastColumnUnion sources ||| rawColumnHoleMask (cosetSolutionEdges depthSixADMPADRepairs corner)) ==
      rawFullColumns)

theorem checkADMPADRow_sound {corner : Fin 40320} {packet : ADMPADRowPacket}
    (checked : checkADMPADRow corner packet = true) :
    CosetRowSound depthSixADMPADPosition 20 corner physicalBits := by
  apply checkCosetColumnsAt_sound (sources := packet.sources) depthSixADMPADEntry_checked depthSixADMPADEntry_fit
    depthSixADMPADEntryCorners_correct depthSixADMPADColumnShift_valid depthSixADMPADPrior_sound
    (depthSixADMPADRepairColumns_sound corner)
  have components := Bool.and_eq_true_iff.mp checked
  simp only [checkCosetColumnsAt]
  refine Bool.and_eq_true_iff.mpr ⟨?_, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
  · simpa only [CosetColumnSource.checkPacked_eq recordedCornerRankTable_checked] using components.1
  · simpa only [admpadFastColumnUnion_eq] using components.2

def admpadRepresentativeSlot (b : Fin 173) (i : Fin 16) : Fin 2768 :=
  ⟨16 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩

abbrev ADMPADColumnBlock := Vector ADMPADRowPacket 16

def checkADMPADColumnBlock (b : Fin 173) (block : ADMPADColumnBlock) : Bool :=
  (List.finRange 16).all fun i =>
    checkADMPADRow (depthSixADMPADRepresentativeRank (admpadRepresentativeSlot b i)) block[i.val]

theorem depthSixADMPAD_representative_rows_of_column_blocks (blocks : Fin 173 → ADMPADColumnBlock)
    (checked : ∀ b, checkADMPADColumnBlock b (blocks b) = true) (r : Fin 2768) :
    CosetRowSound depthSixADMPADPosition 20 (depthSixADMPADRepresentativeRank r) physicalBits := by
  let b : Fin 173 := ⟨r.val / 16, by have := r.isLt; omega⟩
  let i : Fin 16 := ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩
  have eq : admpadRepresentativeSlot b i = r := Fin.ext (Nat.div_add_mod _ _)
  have row := List.all_eq_true.mp (checked b) i (List.mem_finRange i)
  have sound := checkADMPADRow_sound row
  rw [← eq]
  exact sound

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
