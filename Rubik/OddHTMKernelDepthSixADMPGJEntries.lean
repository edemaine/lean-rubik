module

public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck0
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck1
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck2
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck3
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck4
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck5
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck6
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck7
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck8
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck9
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck10
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck11
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck12
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck13
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck14
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck15
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck16
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck17
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck18
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck19
public import Rubik.OddHTMKernelDepthSixADMPGJEntryCheck20
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option Elab.async false

open KernelCover PairedPhaseTwo WordCertificate

private theorem admpgjEntryBatch_checked (batch : Fin 21) : checkADMPGJEntryBatch batch = true := by
  fin_cases batch
  · exact admpgjEntryBatch0_checked
  · exact admpgjEntryBatch1_checked
  · exact admpgjEntryBatch2_checked
  · exact admpgjEntryBatch3_checked
  · exact admpgjEntryBatch4_checked
  · exact admpgjEntryBatch5_checked
  · exact admpgjEntryBatch6_checked
  · exact admpgjEntryBatch7_checked
  · exact admpgjEntryBatch8_checked
  · exact admpgjEntryBatch9_checked
  · exact admpgjEntryBatch10_checked
  · exact admpgjEntryBatch11_checked
  · exact admpgjEntryBatch12_checked
  · exact admpgjEntryBatch13_checked
  · exact admpgjEntryBatch14_checked
  · exact admpgjEntryBatch15_checked
  · exact admpgjEntryBatch16_checked
  · exact admpgjEntryBatch17_checked
  · exact admpgjEntryBatch18_checked
  · exact admpgjEntryBatch19_checked
  · exact admpgjEntryBatch20_checked

private theorem admpgjEntry_checks (j : Fin 651) : checkADMPGJEntry j = true := by
  let batch : Fin 21 := ⟨j.val / 31, by have := j.isLt; omega⟩
  let slot : Fin 31 := ⟨j.val % 31, Nat.mod_lt _ (by decide)⟩
  have eq : admpgjEntrySlot batch slot = j := Fin.ext (Nat.div_add_mod _ _)
  have check := List.all_eq_true.mp (admpgjEntryBatch_checked batch) slot (List.mem_finRange slot)
  rw [eq] at check
  exact check

theorem depthSixADMPGJEntry_checked (j : Fin 651) :
    (depthSixADMPGJEntry j).check depthSixADMPGJBase = true := by
  have check := admpgjEntry_checks j
  simp only [checkADMPGJEntry, Bool.and_eq_true] at check
  exact check.1.1.1.1

private theorem depthSixADMPGJEntry_length (j : Fin 651) :
    (depthSixADMPGJEntry j).moves.length = 6 ∨ (depthSixADMPGJEntry j).moves.length = 7 := by
  have check := admpgjEntry_checks j
  simp only [checkADMPGJEntry, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at check
  exact check.1.1.1.2

theorem depthSixADMPGJRadius_cases (j : Fin 651) : depthSixADMPGJRadius j = 14 ∨ depthSixADMPGJRadius j = 13 := by
  unfold depthSixADMPGJRadius
  rcases depthSixADMPGJEntry_length j with r | r <;> simp [r]

theorem depthSixADMPGJEntry_fit (j : Fin 651) :
    (depthSixADMPGJEntry j).moves.length + depthSixADMPGJRadius j ≤ 20 := by
  unfold depthSixADMPGJRadius
  rcases depthSixADMPGJEntry_length j with r | r <;> simp [r]

theorem depthSixADMPGJEntryCorners_correct (j : Fin 651) (i : Fin 8) :
    (depthSixADMPGJEntryCorners j)[i.val] = corners (routedPhaseWord (depthSixADMPGJEntry j).shift) i := by
  have check := admpgjEntry_checks j
  simp only [checkADMPGJEntry, Bool.and_eq_true] at check
  exact beq_iff_eq.mp (List.all_eq_true.mp check.1.1.2 i (List.mem_finRange i))

theorem depthSixADMPGJEntryMiddle_correct (j : Fin 651) (lane : Fin 24) :
    depthSixADMPGJEntryMiddle j lane = (step (routedPhaseWord (depthSixADMPGJEntry j).shift) (0, 0, lane)).2.2 := by
  have check := admpgjEntry_checks j
  simp only [checkADMPGJEntry, Bool.and_eq_true] at check
  unfold depthSixADMPGJEntryMiddle
  rw [beq_iff_eq.mp check.2]
  exact recordedMiddleProduct_step _ _

def depthSixADMPGJColumnShift (j : Fin 651) : RawColumnRoute :=
  rawPhaseRouteWord phaseRawMoveRoute (depthSixADMPGJEdgeWord j)

theorem depthSixADMPGJColumnShift_valid (j : Fin 651) :
    (depthSixADMPGJColumnShift j).Valid (rawEdgeMul (routedPhaseWord (depthSixADMPGJEntry j).shift)) := by
  have edgeEq : edges (routedPhaseWord (depthSixADMPGJEdgeWord j)) =
      edges (routedPhaseWord (depthSixADMPGJEntry j).shift) := by
    apply Equiv.ext
    intro i
    have check := admpgjEntry_checks j
    simp only [checkADMPGJEntry, Bool.and_eq_true] at check
    exact beq_iff_eq.mp (List.all_eq_true.mp check.1.2 i (List.mem_finRange i))
  have rankEq : rawEdgeMul (routedPhaseWord (depthSixADMPGJEdgeWord j)) =
      rawEdgeMul (routedPhaseWord (depthSixADMPGJEntry j).shift) := by
    funext i
    simp only [rawEdgeMul, edgeEq]
    rfl
  rw [← rankEq]
  exact rawPhaseRouteWord_valid phaseRawMoveRoute_valid (depthSixADMPGJEdgeWord j)

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
