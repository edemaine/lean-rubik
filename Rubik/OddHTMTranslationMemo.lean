module

public import Rubik.OddHTMRowBitmap
import Std.Data.HashMap.Lemmas
import Mathlib.Tactic

/-! Cache work shared by equal phase-two shifts. An unchanged fallback
lets the same checker handle shifts that were absent from the cache. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.CosetBitmap

structure TranslationMemo (A : Type) where
  entries : Std.HashMap DensePhaseTwo A
  fallback : preservedPhase → A

def TranslationMemo.build {A : Type} (shifts : List preservedPhase) (value : preservedPhase → A) :
    TranslationMemo A :=
  ⟨shifts.foldl (fun m a =>
    let key := rowCoords a
    if m.contains key then m else m.insert key (value a)) {}, value⟩

def TranslationMemo.get {A : Type} (memo : TranslationMemo A) (a : preservedPhase) : A :=
  match memo.entries[rowCoords a]? with
  | some x => x
  | none => memo.fallback a

theorem TranslationMemo.build_get {A : Type} (shifts : List preservedPhase)
    (value : preservedPhase → A) (a : preservedPhase) :
    (build shifts value).get a = value a := by
  let valid (m : Std.HashMap DensePhaseTwo A) :=
    ∀ (s : preservedPhase) (x : A), m[rowCoords s]? = some x → x = value s
  have hinj : Function.Injective rowCoords := densePhaseTwo.injective.comp phaseCoordinates_bijective.1
  have h : valid (build shifts value).entries := by
    unfold build
    dsimp only
    apply List.foldlRecOn (motive := valid)
    · intro s x h
      simp at h
    · intro m hm b _
      split
      · exact hm
      · intro s x hx
        rw [Std.HashMap.getElem?_insert] at hx
        split at hx
        · rename_i he
          exact (Option.some.inj hx).symm.trans (congrArg value (hinj (beq_iff_eq.mp he)))
        · exact hm s x hx
  unfold get
  split
  · exact h _ _ (by assumption)
  · rfl

end Rubik.Cube.Odd.HTM.CosetBitmap
