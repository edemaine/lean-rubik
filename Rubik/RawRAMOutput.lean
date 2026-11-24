module

public import Rubik.RawSolverRAM
import Mathlib.Tactic

/-! Read the complete physical solution from the native solver's output. -/

@[expose] public section

namespace Rubik.Cube.RawSolverRAM

open Cslib.WordRAM

def decodeMove (m value : ℕ) : Option (Move m) :=
  if h : value / 18 < m + 1 then
    let tag := value % 18
    let axis := match tag / 6 with
      | 0 => Axis.x
      | 1 => Axis.y
      | _ => Axis.z
    let side := decide (tag % 6 ≥ 3)
    let angle := match tag % 3 with
      | 0 => Angle.positive
      | 1 => Angle.half
      | _ => Angle.negative
    some (axis, (⟨value / 18, h⟩, side), angle)
  else none

@[simp]
theorem decodeMove_encodeMove {m : ℕ} (t : Move m) :
    decodeMove m (ColumnTurnsRAM.encodeMove t) = some t := by
  rcases t with ⟨a, ⟨d, side⟩, angle⟩
  let v := ColumnTurnsRAM.encodeMove (m := m) (a, (d, side), angle)
  let tag := ColumnTurnsRAM.turnTag a side angle
  have hv : v = 18 * d.val + tag := rfl
  have ht : tag < 18 := ColumnTurnsRAM.turnTag_lt _ _ _
  have hd : v / 18 = d.val := by omega
  have hm : v % 18 = tag := by omega
  change decodeMove m v = _
  unfold decodeMove
  simp only [hd, hm, dite_eq_left d.isLt, Fin.eta]
  cases a <;> cases side <;> cases angle <;>
    simp +decide [tag, ColumnTurnsRAM.turnTag, ColumnTurnsRAM.axisTag, ColumnTurnsRAM.angleTag]

def readOutput (m w n bound : ℕ) (x : Data 123) : Option (List (Move m)) :=
  let base := outputBase m w n bound
  let count := (x.comap routeBank).regs CenterStageRAM.output - base
  let words := (List.range count).map (fun i => x.mem (base + i))
  (words.mapM (decodeMove m)).map (packetWord m w n bound x ++ ·)

set_option maxRecDepth 4000 in
theorem readOutput_eq {m w n bound : ℕ} {x : Data 123} {rest : List (Move m)}
    (hwords : Block.HoldsList (outputBase m w n bound) (rest.map ColumnTurnsRAM.encodeMove) x.mem)
    (hcount : (x.comap routeBank).regs CenterStageRAM.output = outputBase m w n bound + rest.length) :
    readOutput m w n bound x = some (packetWord m w n bound x ++ rest) := by
  let base := outputBase m w n bound
  have hlist : (List.range rest.length).map (fun i => x.mem (base + i)) =
      rest.map ColumnTurnsRAM.encodeMove := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      rw [List.getElem_map, List.getElem_range]
      exact hwords ⟨j, hj'⟩
  unfold readOutput
  simp only [hcount, Nat.add_sub_cancel_left]
  change (((List.range rest.length).map (fun i => x.mem (base + i))).mapM
    (decodeMove m)).map (packetWord m w n bound x ++ ·) = _
  rw [hlist]
  have he (moves : List (Move m)) :
      (moves.map ColumnTurnsRAM.encodeMove).mapM (decodeMove m) = some moves := by
    induction moves with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons, List.mapM_cons, decodeMove_encodeMove, ih]
      rfl
  rw [he]
  rfl

end Rubik.Cube.RawSolverRAM
