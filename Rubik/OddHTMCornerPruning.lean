module

public import Rubik.OddHTMCompactPhase
public import Rubik.OddHTMEdgePruning
public import Rubik.OddHTMJobCount
public meta import Rubik.OddHTMCompactPhase
public meta import Rubik.OddHTMJobCount
import Mathlib.Tactic

/-! A checked pattern database for the seven independent corner twists.
Its estimate can be combined with the edge estimate by taking the maximum. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def PhaseJobMove.stepTwists (move : PhaseJobMove) (twists : TwistKey) : TwistKey :=
  let full := extendTwists twists
  fun i =>
    let (source, twist) := move.cornerPull[i.val]
    twist + full source

theorem phaseJobMove_stepTwists (w : List Turn) (t : Turn) :
    (phaseJobMove t).stepTwists (cornerTwistKey w) = cornerTwistKey (w ++ [t]) := by
  funext i
  simp only [PhaseJobMove.stepTwists, phaseJobMove, Vector.getElem_ofFn, extendTwists_word,
    cornerTwistKey, cornerOccupants_append_turn, CornerAction.comp]
  rfl

def cornerGoal : TwistKey := cornerTwistKey []

def generateCornerDistances : ByteArray := Id.run do
  let mut table := (ByteArray.mk (Array.replicate 2187 0)).set! (twistCode cornerGoal) 1
  let mut frontier := #[Vector.ofFn cornerGoal]
  for radius in [1:16] do
    let mut next := #[]
    for twists in frontier do
      for (_, move) in phaseJobMoves do
        let hit := Vector.ofFn (move.stepTwists (fun i => twists[i.val]))
        let key := twistCode (fun i => hit[i.val])
        if table[key]?.getD 0 == 0 then
          table := table.set! key (UInt8.ofNat (radius + 1))
          next := next.push hit
    if next.isEmpty then break
    frontier := next
  return table

def cornerDistance (table : ByteArray) (key : TwistKey) : Nat :=
  (table[twistCode key]?.getD 0).toNat - 1

def checkCornerDistances (table : ByteArray) : Bool :=
  (cornerDistance table cornerGoal == 0) &&
    (twistVectors 7).all fun twists =>
      phaseJobMoves.all fun (_, move) =>
        decide (cornerDistance table twists ≤ cornerDistance table (move.stepTwists twists) + 1)

theorem cornerDistance_checked_step {table : ByteArray} (h : checkCornerDistances table = true)
    (w : List Turn) (t : Turn) :
    cornerDistance table (cornerTwistKey w) ≤ cornerDistance table (cornerTwistKey (w ++ [t])) + 1 := by
  have hcheck := (Bool.and_eq_true_iff.mp h).2
  have hturn : (t, phaseJobMove t) ∈ phaseJobMoves :=
    List.mem_map.mpr ⟨t, mem_turns t, rfl⟩
  have htwists : cornerTwistKey w ∈ twistVectors 7 := mem_twistVectors _
  have hstep := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp hcheck (cornerTwistKey w) htwists) _ hturn)
  change cornerDistance table (cornerTwistKey w) ≤
    cornerDistance table ((phaseJobMove t).stepTwists (cornerTwistKey w)) + 1 at hstep
  rwa [phaseJobMove_stepTwists] at hstep

theorem cornerDistance_lower_bound {table : ByteArray} (h : checkCornerDistances table = true)
    (w u : List Turn) (hgoal : phaseOne (eval action (w ++ u)) = phaseOne 1) :
    cornerDistance table (cornerTwistKey w) ≤ u.length := by
  induction u generalizing w with
  | nil =>
    rw [List.append_nil] at hgoal
    have hkey : cornerTwistKey w = cornerGoal := by
      have hk := congrArg decodeJobKey hgoal
      rw [decodeJobKey_word, ← show eval action ([] : List Turn) = 1 by simp, decodeJobKey_word] at hk
      exact congrArg Prod.snd hk
    rw [hkey, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
    exact Nat.zero_le _
  | cons t u ih =>
    have hnext : phaseOne (eval action ((w ++ [t]) ++ u)) = phaseOne 1 := by
      simpa only [List.append_assoc, List.singleton_append] using hgoal
    have h₁ := cornerDistance_checked_step h w t
    have h₂ := ih (w ++ [t]) hnext
    simp only [List.length_cons]
    omega

set_option maxRecDepth 16384 in
theorem generatedCornerDistances_checked : checkCornerDistances generateCornerDistances = true := by
  decide +native

def combinedPhaseOneEstimate (key : PhaseKey) : Nat :=
  max (edgePruningEstimate generateEdgeDistances key)
    (cornerDistance generateCornerDistances (decodeJobKey key).2)

theorem combinedPhaseOneEstimate_lower_bound (w u : List Turn)
    (hgoal : phaseOne (eval action (w ++ u)) = phaseOne 1) :
    combinedPhaseOneEstimate (phaseOne (eval action w)) ≤ u.length := by
  unfold combinedPhaseOneEstimate
  rw [decodeJobKey_word]
  exact max_le (generatedEdgePruning_lower_bound w u hgoal)
    (cornerDistance_lower_bound generatedCornerDistances_checked w u hgoal)

end Rubik.Cube.Odd.HTM
