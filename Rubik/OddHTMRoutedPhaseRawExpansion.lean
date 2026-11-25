module

public import Rubik.OddHTMRoutedPhaseRawOrbitReplay
public import Rubik.OddHTMKernelRawCosetColumnCover

/-! Extend a saved outer-edge certificate by one subgroup turn.
A full predecessor supplies every column without permuting its bitmap. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

inductive RawColumnExpansion where
  | replay (row : RawColumnReplayRow)
  | full (corner : Fin 40320) (pred : RawColumnPredecessor)

def RawColumnExpansion.corner : RawColumnExpansion → Fin 40320
  | .replay row => row.corner
  | .full corner _ => corner

def RawColumnExpansion.columns : RawColumnExpansion → Nat
  | .replay row => row.columns
  | .full _ _ => rawFullColumns

def RawColumnExpansion.check (prior : Fin 40320 → Nat) : RawColumnExpansion → Bool
  | .replay row => row.check phaseRawMoveRoute phaseRawOrbitRoute prior 0
  | .full corner pred => pred.check corner && (prior pred.anchor == rawFullColumns)

private theorem rawFullColumns_marked (edge : Fin 40320) :
    rawFullColumns.testBit edge.val = true := by
  rw [rawFullColumns, Nat.testBit_two_pow_sub_one, decide_eq_true edge.isLt]

theorem RawColumnExpansion.sound {radius : Nat} {prior : Fin 40320 → Nat}
    (proved : ∀ c, RawColumnSound radius c (prior c)) {row : RawColumnExpansion}
    (checked : row.check prior = true) : RawColumnSound (radius + 1) row.corner row.columns := by
  cases row with
  | replay row =>
    exact RawColumnReplayRow.sound phaseRawMoveRoute_valid phaseRawOrbitRoute_valid proved
      (fun _ _ absent => by simp at absent) checked
  | full c pred =>
    obtain ⟨corner, full⟩ := Bool.and_eq_true_iff.mp checked
    have pulled := pred.sound phaseRawMoveRoute_valid phaseRawOrbitRoute_valid proved corner
    intro g hc _
    apply pulled g hc
    unfold RawColumnPredecessor.pull
    cases pred.move with
    | none =>
      simp only [Option.map_none, Option.getD_none]
      rw [RawColumnRoute.apply_testBit (phaseRawOrbitRoute_valid _ _), beq_iff_eq.mp full]
      exact rawFullColumns_marked _
    | some t =>
      simp only [Option.map_some, Option.getD_some]
      rw [RawColumnRoute.apply_testBit (phaseRawMoveRoute_valid t),
        RawColumnRoute.apply_testBit (phaseRawOrbitRoute_valid _ _), beq_iff_eq.mp full]
      exact rawFullColumns_marked _

def savedRawColumnExpansion (rows : List RawColumnExpansion) (corner : Fin 40320) : Nat :=
  ((rows.find? fun row => row.corner == corner).map RawColumnExpansion.columns).getD 0

theorem savedRawColumnExpansion_sound {radius : Nat} {prior : Fin 40320 → Nat}
    (proved : ∀ c, RawColumnSound radius c (prior c)) {rows : List RawColumnExpansion}
    (checked : rows.all (RawColumnExpansion.check prior) = true) (c : Fin 40320) :
    RawColumnSound (radius + 1) c (savedRawColumnExpansion rows c) := by
  unfold savedRawColumnExpansion
  cases found : rows.find? (fun row => row.corner == c) with
  | none =>
    intro g hc absent
    simp at absent
  | some row =>
    have used := List.mem_of_find?_eq_some found
    have same := beq_iff_eq.mp (List.find?_some
      (p := fun row : RawColumnExpansion => row.corner == c) found)
    exact same ▸ RawColumnExpansion.sound proved (List.all_eq_true.mp checked row used)

def chooseRawColumnExpansion (cut : Nat) (low high : Fin 40320 → Nat) (c : Fin 40320) : Nat :=
  if c.val < cut then low c else high c

theorem chooseRawColumnExpansion_sound {r cut : Nat} {low high : Fin 40320 → Nat}
    (left : ∀ c, RawColumnSound r c (low c)) (right : ∀ c, RawColumnSound r c (high c))
    (c : Fin 40320) : RawColumnSound r c (chooseRawColumnExpansion cut low high c) := by
  unfold chooseRawColumnExpansion
  split
  · exact left c
  · exact right c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
