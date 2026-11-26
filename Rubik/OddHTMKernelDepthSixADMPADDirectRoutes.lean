module

public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart0
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart1
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart2
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart3
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart4
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart5
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart6
public import Rubik.OddHTMKernelDepthSixADMPADDirectRoutePart7
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

def depthSixADMPADDirectIndex (j : Fin 305) : Option (Fin 64) :=
  (#v[
  none, some 41, some 16, none, some 9, some 56, none, some 25,
  some 1, none, some 39, some 58, none, some 32, some 49, none,
  some 5, some 23, none, some 43, some 4, none, some 33, some 61,
  some 17, some 26, some 15, none, some 0, some 22, some 11, none,
  some 38, some 6, none, some 37, some 36, some 44, some 45, some 20,
  none, some 8, some 62, none, some 21, some 14, none, none,
  some 53, some 29, none, some 19, none, some 59, some 3, some 50,
  some 51, none, some 2, none, some 10, some 30, some 24, some 55,
  some 12, some 52, some 5, none, none, some 42, some 6, none,
  none, none, none, none, none, none, some 9, some 47,
  none, some 31, some 4, none, some 13, none, some 44, some 60,
  some 57, none, some 3, some 46, some 54, none, none, some 1,
  none, some 18, some 48, some 17, some 40, some 63, none, some 8,
  none, none, some 34, some 2, none, none, none, none,
  some 28, some 27, none, some 0, none, none, none, some 14,
  some 7, some 35, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, some 40, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none, none, none, none, none, some 61, none, none,
  none, none, some 20, none, none, none, none, none,
  none, none, none, none, none, none, none, none,
  none
  ] : Vector (Option (Fin 64)) 305)[j.val]

def depthSixADMPADDirectRepresentative (r : Fin 64) : Fin 305 :=
  (#v[
  28, 8, 58, 54, 20, 16, 33, 120,
  41, 4, 60, 30, 64, 84, 45, 26,
  2, 24, 97, 51, 39, 44, 29, 17,
  62, 7, 25, 113, 112, 49, 61, 81,
  13, 22, 106, 121, 36, 35, 32, 10,
  100, 1, 69, 19, 37, 38, 91, 79,
  98, 14, 55, 56, 65, 48, 92, 63,
  5, 88, 11, 53, 87, 23, 42, 101
  ] : Vector (Fin 305) 64)[r.val]

def depthSixADMPADDirectRouteTable (r : Fin 64) : RawColumnRoute :=
  (#v[
  depthSixADMPADDirectRoute0, depthSixADMPADDirectRoute1, depthSixADMPADDirectRoute2, depthSixADMPADDirectRoute3, depthSixADMPADDirectRoute4, depthSixADMPADDirectRoute5, depthSixADMPADDirectRoute6, depthSixADMPADDirectRoute7,
  depthSixADMPADDirectRoute8, depthSixADMPADDirectRoute9, depthSixADMPADDirectRoute10, depthSixADMPADDirectRoute11, depthSixADMPADDirectRoute12, depthSixADMPADDirectRoute13, depthSixADMPADDirectRoute14, depthSixADMPADDirectRoute15,
  depthSixADMPADDirectRoute16, depthSixADMPADDirectRoute17, depthSixADMPADDirectRoute18, depthSixADMPADDirectRoute19, depthSixADMPADDirectRoute20, depthSixADMPADDirectRoute21, depthSixADMPADDirectRoute22, depthSixADMPADDirectRoute23,
  depthSixADMPADDirectRoute24, depthSixADMPADDirectRoute25, depthSixADMPADDirectRoute26, depthSixADMPADDirectRoute27, depthSixADMPADDirectRoute28, depthSixADMPADDirectRoute29, depthSixADMPADDirectRoute30, depthSixADMPADDirectRoute31,
  depthSixADMPADDirectRoute32, depthSixADMPADDirectRoute33, depthSixADMPADDirectRoute34, depthSixADMPADDirectRoute35, depthSixADMPADDirectRoute36, depthSixADMPADDirectRoute37, depthSixADMPADDirectRoute38, depthSixADMPADDirectRoute39,
  depthSixADMPADDirectRoute40, depthSixADMPADDirectRoute41, depthSixADMPADDirectRoute42, depthSixADMPADDirectRoute43, depthSixADMPADDirectRoute44, depthSixADMPADDirectRoute45, depthSixADMPADDirectRoute46, depthSixADMPADDirectRoute47,
  depthSixADMPADDirectRoute48, depthSixADMPADDirectRoute49, depthSixADMPADDirectRoute50, depthSixADMPADDirectRoute51, depthSixADMPADDirectRoute52, depthSixADMPADDirectRoute53, depthSixADMPADDirectRoute54, depthSixADMPADDirectRoute55,
  depthSixADMPADDirectRoute56, depthSixADMPADDirectRoute57, depthSixADMPADDirectRoute58, depthSixADMPADDirectRoute59, depthSixADMPADDirectRoute60, depthSixADMPADDirectRoute61, depthSixADMPADDirectRoute62, depthSixADMPADDirectRoute63
  ] : Vector RawColumnRoute 64)[r.val]

private theorem depthSixADMPADDirectRouteTable_valid (r : Fin 64) :
    (depthSixADMPADDirectRouteTable r).Valid
      (rawEdgeMul (routedPhaseWord (depthSixADMPADEntry (depthSixADMPADDirectRepresentative r)).shift)) := by
  fin_cases r
  · exact depthSixADMPADDirectRoute0_valid
  · exact depthSixADMPADDirectRoute1_valid
  · exact depthSixADMPADDirectRoute2_valid
  · exact depthSixADMPADDirectRoute3_valid
  · exact depthSixADMPADDirectRoute4_valid
  · exact depthSixADMPADDirectRoute5_valid
  · exact depthSixADMPADDirectRoute6_valid
  · exact depthSixADMPADDirectRoute7_valid
  · exact depthSixADMPADDirectRoute8_valid
  · exact depthSixADMPADDirectRoute9_valid
  · exact depthSixADMPADDirectRoute10_valid
  · exact depthSixADMPADDirectRoute11_valid
  · exact depthSixADMPADDirectRoute12_valid
  · exact depthSixADMPADDirectRoute13_valid
  · exact depthSixADMPADDirectRoute14_valid
  · exact depthSixADMPADDirectRoute15_valid
  · exact depthSixADMPADDirectRoute16_valid
  · exact depthSixADMPADDirectRoute17_valid
  · exact depthSixADMPADDirectRoute18_valid
  · exact depthSixADMPADDirectRoute19_valid
  · exact depthSixADMPADDirectRoute20_valid
  · exact depthSixADMPADDirectRoute21_valid
  · exact depthSixADMPADDirectRoute22_valid
  · exact depthSixADMPADDirectRoute23_valid
  · exact depthSixADMPADDirectRoute24_valid
  · exact depthSixADMPADDirectRoute25_valid
  · exact depthSixADMPADDirectRoute26_valid
  · exact depthSixADMPADDirectRoute27_valid
  · exact depthSixADMPADDirectRoute28_valid
  · exact depthSixADMPADDirectRoute29_valid
  · exact depthSixADMPADDirectRoute30_valid
  · exact depthSixADMPADDirectRoute31_valid
  · exact depthSixADMPADDirectRoute32_valid
  · exact depthSixADMPADDirectRoute33_valid
  · exact depthSixADMPADDirectRoute34_valid
  · exact depthSixADMPADDirectRoute35_valid
  · exact depthSixADMPADDirectRoute36_valid
  · exact depthSixADMPADDirectRoute37_valid
  · exact depthSixADMPADDirectRoute38_valid
  · exact depthSixADMPADDirectRoute39_valid
  · exact depthSixADMPADDirectRoute40_valid
  · exact depthSixADMPADDirectRoute41_valid
  · exact depthSixADMPADDirectRoute42_valid
  · exact depthSixADMPADDirectRoute43_valid
  · exact depthSixADMPADDirectRoute44_valid
  · exact depthSixADMPADDirectRoute45_valid
  · exact depthSixADMPADDirectRoute46_valid
  · exact depthSixADMPADDirectRoute47_valid
  · exact depthSixADMPADDirectRoute48_valid
  · exact depthSixADMPADDirectRoute49_valid
  · exact depthSixADMPADDirectRoute50_valid
  · exact depthSixADMPADDirectRoute51_valid
  · exact depthSixADMPADDirectRoute52_valid
  · exact depthSixADMPADDirectRoute53_valid
  · exact depthSixADMPADDirectRoute54_valid
  · exact depthSixADMPADDirectRoute55_valid
  · exact depthSixADMPADDirectRoute56_valid
  · exact depthSixADMPADDirectRoute57_valid
  · exact depthSixADMPADDirectRoute58_valid
  · exact depthSixADMPADDirectRoute59_valid
  · exact depthSixADMPADDirectRoute60_valid
  · exact depthSixADMPADDirectRoute61_valid
  · exact depthSixADMPADDirectRoute62_valid
  · exact depthSixADMPADDirectRoute63_valid

/-- Verify that each entry using a direct route has the same edge action as its representative. -/
def checkADMPADDirectIndex (j : Fin 305) : Bool :=
  match depthSixADMPADDirectIndex j with
  | none => true
  | some r =>
      (List.finRange 8).all fun i =>
        edges (routedPhaseWord (depthSixADMPADEdgeWord (depthSixADMPADDirectRepresentative r))) i ==
          edges (routedPhaseWord (depthSixADMPADEdgeWord j)) i

private theorem checkADMPADDirectIndex_checked (j : Fin 305) : checkADMPADDirectIndex j = true := by
  have checks : (List.finRange 305).all checkADMPADDirectIndex = true := by decide +kernel
  exact List.all_eq_true.mp checks j (List.mem_finRange j)

private theorem depthSixADMPADEdgeRank_eq (j : Fin 305) :
    rawEdgeMul (routedPhaseWord (depthSixADMPADEdgeWord j)) =
      rawEdgeMul (routedPhaseWord (depthSixADMPADEntry j).shift) := by
  funext e
  apply Fin.ext
  have original := rawPhaseRouteWord_valid phaseRawMoveRoute_valid (depthSixADMPADEdgeWord j)
  rw [← original.pull e]
  exact (depthSixADMPADColumnShift_valid j).pull e

def depthSixADMPADSelectedColumnShift (j : Fin 305) : RawColumnRoute :=
  match depthSixADMPADDirectIndex j with
  | none => depthSixADMPADColumnShift j
  | some r => depthSixADMPADDirectRouteTable r

theorem depthSixADMPADSelectedColumnShift_valid (j : Fin 305) :
    (depthSixADMPADSelectedColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthSixADMPADEntry j).shift)) := by
  unfold depthSixADMPADSelectedColumnShift
  cases h : depthSixADMPADDirectIndex j with
  | none => exact depthSixADMPADColumnShift_valid j
  | some r =>
      have checked := checkADMPADDirectIndex_checked j
      unfold checkADMPADDirectIndex at checked
      rw [h] at checked
      have edgeEq : edges (routedPhaseWord (depthSixADMPADEdgeWord (depthSixADMPADDirectRepresentative r))) =
          edges (routedPhaseWord (depthSixADMPADEdgeWord j)) := by
        apply Equiv.ext
        intro i
        exact beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_finRange i))
      have rankEq : rawEdgeMul (routedPhaseWord (depthSixADMPADEdgeWord (depthSixADMPADDirectRepresentative r))) =
          rawEdgeMul (routedPhaseWord (depthSixADMPADEdgeWord j)) := by
        funext e
        simp only [rawEdgeMul, edgeEq]
        rfl
      have image := (depthSixADMPADEdgeRank_eq (depthSixADMPADDirectRepresentative r)).symm.trans
        (rankEq.trans (depthSixADMPADEdgeRank_eq j))
      rw [← image]
      exact depthSixADMPADDirectRouteTable_valid r

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
