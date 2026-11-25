module

public import Rubik.OddHTMRoutedPhaseMoveChecksA
public import Rubik.OddHTMRoutedPhaseMoveChecksB
public import Rubik.OddHTMRoutedPhaseMoveChecksC
public import Rubik.OddHTMRoutedPhaseMoveChecksD
public import Rubik.OddHTMRoutedPhaseMoveChecksE
public import Rubik.OddHTMRoutedPhaseMoveChecksF
public import Rubik.OddHTMRoutedPhaseMoveChecksG
public import Rubik.OddHTMRoutedPhaseMoveChecksH
public import Rubik.OddHTMRoutedPhaseMoveChecksI
public import Rubik.OddHTMRoutedPhaseMoveChecksJ
import Mathlib.Tactic

/-! Certified swaps for every phase-two generator. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open Network PairedPhaseTwo

theorem recordedEdgeChunks_checked (i : Fin 10) (b : Fin 21) :
    recordedMoves[i.val].checkEdgeChunk b = true := by
  fin_cases i
  · exact edgeChunksA_checked b
  · exact edgeChunksB_checked b
  · exact edgeChunksC_checked b
  · exact edgeChunksD_checked b
  · exact edgeChunksE_checked b
  · exact edgeChunksF_checked b
  · exact edgeChunksG_checked b
  · exact edgeChunksH_checked b
  · exact edgeChunksI_checked b
  · exact edgeChunksJ_checked b

theorem recordedPulls_valid (i : Fin 10) :
    recordedMoves[i.val].pull.Valid (recordedInverse i) :=
  recordedPull_valid i (recordedEdgeChunks_checked i)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
