module

public import Rubik.Slotnet61Idle
public meta import Rubik.Speffz
public meta import Lean
import Mathlib.Tactic

/-! Read and check the physical witnesses shared by the two routing phases. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Slotnet59 Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

-- Parse the witness once. The kernel checks the resulting moves against
-- the specified permutations, idle action and length bounds.
scoped elab "rowWord% " text:str : term => do
  let some moves := parseReferenceWord text.getString | throwError "Invalid row word"
  letI : Lean.ToExpr Axis :=
    ⟨fun a => Lean.mkConst (match a with | .x => ``Axis.x | .y => ``Axis.y | .z => ``Axis.z),
      Lean.mkConst ``Axis⟩
  letI : Lean.ToExpr Angle :=
    ⟨fun a => Lean.mkConst (match a with
      | .positive => ``Angle.positive | .negative => ``Angle.negative | .half => ``Angle.half),
      Lean.mkConst ``Angle⟩
  return Lean.toExpr moves

/-- Each row word acts as advertised on the reference orbit, cancels off
the selected rows and fits the fixed preparation and switching budgets. -/
def stageCheck (t : OneTurnStage) : Bool :=
  t.checkReference && checkIdle t && decide (t.baseline.length ≤ 64 ∧ t.switch.length ≤ 52)

end Rubik.Cube.Slotnet61.Lookahead
