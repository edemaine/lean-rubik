module

public import Rubik.RawRAMInput
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

/-! The concrete four-by-four reference enumeration used by the input encoding. -/

@[expose] public section

namespace Rubik.Cube.RawSolverRAM

def coordinates : List (Coord 1) := do
  let d ← List.finRange 2
  let sign ← [false, true]
  return (d, sign)

def refSlots : List (Slot 1) := do
  let x ← coordinates
  let y ← coordinates
  let z ← coordinates
  let a ← [Axis.x, .y, .z]
  let sign ← [false, true]
  return ((x, y, z), a, sign)

def referenceStickers : List (Sticker 1) :=
  refSlots.filterMap fun s => if h : OnSurface s then some ⟨s, h⟩ else none

theorem referenceStickers_length : referenceStickers.length = 96 := by
  decide +kernel

theorem referenceStickers_nodup : referenceStickers.Nodup := by
  decide +kernel

private theorem referenceStickers_complete (s : Sticker 1) : s ∈ referenceStickers := by
  rcases s with ⟨⟨⟨x, y, z⟩, a, sign⟩, hs⟩
  have hc (c : Coord 1) : c ∈ coordinates := by
    rcases c with ⟨d, sign⟩
    exact List.mem_flatMap.mpr ⟨d, List.mem_finRange d, by cases sign <;> simp⟩
  unfold referenceStickers
  apply List.mem_filterMap.mpr
  refine ⟨((x, y, z), a, sign), ?_, by simp [hs]⟩
  exact List.mem_flatMap.mpr ⟨x, hc x, List.mem_flatMap.mpr ⟨y, hc y,
    List.mem_flatMap.mpr ⟨z, hc z, List.mem_flatMap.mpr
      ⟨a, by cases a <;> simp, by cases sign <;> simp⟩⟩⟩⟩

def referenceIndex (s : Sticker 1) : Fin referenceStickers.length :=
  (referenceStickers.finIdxOf? s).getD ⟨0, referenceStickers_length.symm ▸ (by decide : 0 < 96)⟩

theorem referenceIndex_spec (s : Sticker 1) :
    referenceStickers[referenceIndex s] = s := by
  have h : (referenceStickers.finIdxOf? s).isSome := by
    simpa only [List.isSome_finIdxOf?, List.contains_iff_mem] using referenceStickers_complete s
  cases hidx : referenceStickers.finIdxOf? s with
  | none => simp only [hidx, Option.isSome_none, Bool.false_eq_true] at h
  | some i =>
    have hi : referenceIndex s = i := by simp [referenceIndex, hidx]
    exact (congrArg (fun j : Fin referenceStickers.length => referenceStickers[j]) hi).trans
      (List.finIdxOf?_eq_some_iff.mp hidx).1

/-- The 96 sticker keys are ordered by coordinates, followed by normal axis and sign. -/
def standardReference : Sticker 1 ≃ Fin 96 :=
  (show Sticker 1 ≃ Fin referenceStickers.length from
    ⟨referenceIndex, fun i => referenceStickers[i], referenceIndex_spec, by
      intro i
      apply Fin.ext
      exact (referenceStickers_nodup.getElem_inj).mp
        (referenceIndex_spec referenceStickers[i])⟩).trans (finCongr referenceStickers_length)

def standardBound : ℕ := (Nat.factorial 96) ^ 2

theorem standardBound_spec : exceptionalConstant ≤ standardBound := by
  rw [exceptionalConstant, ← Nat.card_eq_fintype_card, Nat.card_perm,
    Nat.card_congr standardReference, Nat.card_fin]
  exact le_rfl

/-- The executable input encoding for the fixed solver, with the reference
enumeration and preprocessing bound set once for all side lengths. -/
def standardInput {m : ℕ} (w : ℕ) (q : State m) : Cslib.WordRAM.Data 123 :=
  prepare w standardBound standardReference q

end Rubik.Cube.RawSolverRAM
