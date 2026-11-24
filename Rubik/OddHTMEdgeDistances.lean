module

public import Rubik.OddHTMPhaseEdge
public meta import Rubik.OddHTMPhaseEdge
public meta import Rubik.OddHTMCoverTable
import Mathlib.Tactic

/-! A phase-one pattern database on the middle-edge slots and edge flips.
A local inequality along each turn certifies its lower bounds. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def edgeGoal : CoverKey := (wordEdgePattern []).coverKey

def phaseEdgeMoves : List (Turn × PhaseEdgeMove) := turns.map fun t => (t, phaseEdgeMove t)

/-- Store distance plus one so that zero can indicate an unseen key. -/
def generateEdgeDistances : ByteArray := Id.run do
  let mut table := (ByteArray.mk (Array.replicate keyCapacity 0)).set! edgeGoal.code 1
  let mut frontier := #[edgeGoal]
  for radius in [1:17] do
    let mut next := #[]
    for key in frontier do
      for (_, move) in phaseEdgeMoves do
        let hit := move.step key
        let i := hit.code
        if table[i]?.getD 0 == 0 then
          table := table.set! i (UInt8.ofNat (radius + 1))
          next := next.push hit
    if next.isEmpty then break
    frontier := next
  return table

def edgeDistance (table : ByteArray) (key : CoverKey) : Nat :=
  (table[key.code]?.getD 0).toNat - 1

def checkEdgeDistances (table : ByteArray) : Bool :=
  (edgeDistance table edgeGoal == 0) &&
    middleMasks.all fun middle => flipMasks.all fun flips =>
      let key : CoverKey := (middle, flips)
      phaseEdgeMoves.all fun (_, move) =>
        decide (edgeDistance table key ≤ edgeDistance table (move.step key) + 1)

theorem edgeDistance_checked_step {table : ByteArray} (h : checkEdgeDistances table = true)
    (w : List Turn) (t : Turn) :
    edgeDistance table (wordEdgePattern w).coverKey ≤
      edgeDistance table (wordEdgePattern (w ++ [t])).coverKey + 1 := by
  let p := wordEdgePattern w
  have hv := wordEdgePattern_valid w
  have hm := mem_middleMasks _ (packFamily_four p hv .y)
  have hf := mem_flipMasks _ (packFlips_even p hv)
  have hcheck := (Bool.and_eq_true_iff.mp h).2
  have hturn : (t, phaseEdgeMove t) ∈ phaseEdgeMoves :=
    List.mem_map.mpr ⟨t, mem_turns t, rfl⟩
  have hstep := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck _ hm) _ hf) _ hturn)
  change edgeDistance table (wordEdgePattern w).coverKey ≤
    edgeDistance table ((phaseEdgeMove t).step (wordEdgePattern w).coverKey) + 1 at hstep
  rw [phaseEdgeMove_word] at hstep
  exact hstep

theorem edgeDistance_lower_bound {table : ByteArray} (h : checkEdgeDistances table = true)
    (w u : List Turn) (hgoal : phaseOne (eval action (w ++ u)) = phaseOne 1) :
    edgeDistance table (wordEdgePattern w).coverKey ≤ u.length := by
  induction u generalizing w with
  | nil =>
    rw [List.append_nil] at hgoal
    have hkey : (wordEdgePattern w).coverKey = edgeGoal := by
      have hdecode := congrArg decodeJobKey hgoal
      rw [decodeJobKey_word, ← show eval action ([] : List Turn) = 1 by simp, decodeJobKey_word] at hdecode
      exact congrArg Prod.fst hdecode
    rw [hkey, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
    decide
  | cons t u ih =>
    have hnext : phaseOne (eval action ((w ++ [t]) ++ u)) = phaseOne 1 := by
      simpa only [List.append_assoc, List.singleton_append] using hgoal
    have h₁ := edgeDistance_checked_step h w t
    have h₂ := ih (w ++ [t]) hnext
    simp only [List.length_cons]
    omega

def edgePruningEstimate (table : ByteArray) (labels : PhaseKey) : Nat :=
  edgeDistance table (decodeJobKey labels).1

theorem edgePruningEstimate_lower_bound {table : ByteArray} (h : checkEdgeDistances table = true)
    (w u : List Turn) (hgoal : phaseOne (eval action (w ++ u)) = phaseOne 1) :
    edgePruningEstimate table (phaseOne (eval action w)) ≤ u.length := by
  rw [edgePruningEstimate, decodeJobKey_word]
  exact edgeDistance_lower_bound h w u hgoal

end Rubik.Cube.Odd.HTM
