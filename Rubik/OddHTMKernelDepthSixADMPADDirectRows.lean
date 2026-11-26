module

public import Rubik.OddHTMKernelDepthSixADMPADColumnRows
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutes
public import Rubik.OddHTMRoutedPhaseRawRouteEquality

/-! Use the direct routes in the representative-row checker. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

def admpadDirectColumnUnion : List (CosetColumnSource 305) → Nat
  | [] => 0
  | source :: rest =>
    let orbit := phaseFusedOrbitRoute source.axis source.invert
    (depthSixADMPADSelectedColumnShift source.entry).applyFast
      (orbit.applyFast (depthSixADMPADPrior source.entry source.anchor)) ||| admpadDirectColumnUnion rest

private theorem admpadDirectColumnUnion_eq (sources : List (CosetColumnSource 305)) :
    admpadDirectColumnUnion sources = admpadFastColumnUnion sources := by
  induction sources with
  | nil => rfl
  | cons source rest ih =>
    simp only [admpadDirectColumnUnion, admpadFastColumnUnion, ih,
      RawColumnRoute.applyFast_eq_of_valid (depthSixADMPADSelectedColumnShift_valid source.entry)
        (depthSixADMPADColumnShift_valid source.entry)]

def checkADMPADDirectRow (corner : Fin 40320) (packet : ADMPADRowPacket) : Bool :=
  let sources := packet.sources
  sources.all (fun source => source.checkPacked recordedCornerRankTable depthSixADMPADEntryCorners corner) &&
    ((admpadDirectColumnUnion sources ||| rawColumnHoleMask (cosetSolutionEdges depthSixADMPADRepairs corner)) ==
      rawFullColumns)

def checkADMPADDirectColumnBlock (b : Fin 173) (block : ADMPADColumnBlock) : Bool :=
  (List.finRange 16).all fun i =>
    checkADMPADDirectRow (depthSixADMPADRepresentativeRank (admpadRepresentativeSlot b i)) block[i.val]

theorem checkADMPADColumnBlock_of_direct {b : Fin 173} {block : ADMPADColumnBlock}
    (checked : checkADMPADDirectColumnBlock b block = true) : checkADMPADColumnBlock b block = true := by
  simpa only [checkADMPADDirectColumnBlock, checkADMPADColumnBlock, checkADMPADDirectRow, checkADMPADRow,
    admpadDirectColumnUnion_eq] using checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
