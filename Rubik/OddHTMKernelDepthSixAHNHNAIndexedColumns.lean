module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnRows
public import Rubik.OddHTMKernelIndexedMDMLM11
public import Rubik.OddHTMKernelIndexedMDMLM12
public import Rubik.OddHTMKernelIndexedMDMLM13
public import Rubik.OddHTMKernelIndexedMDMLM14

/-! Use indexed subgroup rows for the whole-column portion of the AHNHNA cover. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

def depthSixAHNHNAIndexedPrior (j : Fin 864) (c : Fin 40320) : RawMixedRow :=
  match depthSixAHNHNARadius j with
  | 11 => indexedMDMLM11.lookup c
  | 12 => indexedMDMLM12.lookup c
  | 13 => indexedMDMLM13.lookup c
  | _ => indexedMDMLM14.lookup c

theorem depthSixAHNHNAIndexedPrior_eq (j : Fin 864) (c : Fin 40320) :
    depthSixAHNHNAIndexedPrior j c = depthSixAHNHNAPrior j c := by
  rcases depthSixAHNHNARadius_cases j with radius | radius | radius | radius <;>
    simp only [depthSixAHNHNAIndexedPrior, depthSixAHNHNAPrior, radius, IndexedRawMixedLayer.lookup_eq]

def checkAHNHNARowColumnsIndexed (packet : AHNHNARowPacket) : Bool :=
  let covered := fastCosetColumnUnionAt depthSixAHNHNAEntryRoute
    (fun j c => (depthSixAHNHNAIndexedPrior j c).1) (packet.columnIndices.map packet.source)
  rawFullColumns ^^^ covered == packet.holes

theorem checkAHNHNARowColumnsIndexed_eq (packet : AHNHNARowPacket) :
    checkAHNHNARowColumnsIndexed packet = checkAHNHNARowColumns packet := by
  simp only [checkAHNHNARowColumnsIndexed, checkAHNHNARowColumns, ahnhnaColumns, depthSixAHNHNAIndexedPrior_eq]

def checkAHNHNARowWithIndexedColumns (corner : Fin 40320) (packet : AHNHNARowPacket) : Bool :=
  checkAHNHNARowGeometry corner packet && checkAHNHNARowColumnsIndexed packet &&
    (List.finRange 24).all (checkAHNHNARowLane corner packet)

theorem checkAHNHNARowWithIndexedColumns_eq (corner : Fin 40320) (packet : AHNHNARowPacket) :
    checkAHNHNARowWithIndexedColumns corner packet = checkAHNHNARow corner packet := by
  simp only [checkAHNHNARowWithIndexedColumns, checkAHNHNARow, checkAHNHNARowColumnsIndexed_eq]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
