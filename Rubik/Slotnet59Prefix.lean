module

public import Rubik.Slotnet59First
import Mathlib.Tactic

/-! The first stage can route around a finite set of states missing from
the suffix. Only the suffix coverage statement needs the full search. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open TwoOptionNetwork

def firstStage : OneTurnStage := firstStages[0]'(by decide)

def packGroups (x : BitVec 24 × BitVec 24) : BitVec 48 := x.2 ++ x.1

def unpackGroups (x : BitVec 48) : BitVec 24 × BitVec 24 :=
  (x.setWidth 24, x.extractLsb' 24 24)

theorem unpack_packGroups (x : BitVec 24 × BitVec 24) : unpackGroups (packGroups x) = x := by
  rcases x with ⟨a, b⟩
  simp only [unpackGroups, packGroups, BitVec.setWidth_append_eq_right, BitVec.extractLsb'_append_eq_left]

def exceptionBucket (x : BitVec 48) : Nat :=
  (x ^^^ (x >>> 16) ^^^ (x >>> 32)).toNat % 128

def exceptionList (buckets : Array (List (BitVec 48))) (key : BitVec 48) : List (BitVec 48) :=
  buckets[exceptionBucket key]?.getD []

def exceptionKey (buckets : Array (List (BitVec 48))) (key : BitVec 48) : Bool :=
  (exceptionList buckets key).contains key

def alternateKey (key : BitVec 48) : BitVec 48 :=
  packGroups (ternaryOption firstStage true
    ((ternaryOption firstStage false).symm (unpackGroups key)))

def checkExceptionBucket (buckets : Array (List (BitVec 48))) (i : Nat) : Bool :=
  (buckets[i]?.getD []).all fun key => !(exceptionKey buckets (alternateKey key))

theorem either_option_hits_suffix (buckets : Array (List (BitVec 48)))
    (checked : ∀ i < 128, checkExceptionBucket buckets i = true)
    (x : BitVec 24 × BitVec 24) :
    ∃ choice, exceptionKey buckets (packGroups (ternaryOption firstStage choice x)) = false := by
  let key := packGroups (ternaryOption firstStage false x)
  cases hm : exceptionKey buckets key with
  | false => exact ⟨false, hm⟩
  | true =>
    have hmem : key ∈ exceptionList buckets key := List.contains_iff_mem.mp hm
    have hi : exceptionBucket key < 128 := Nat.mod_lt _ (by decide)
    have h := List.all_eq_true.mp (checked (exceptionBucket key) hi) key hmem
    rw [Bool.not_eq_true'] at h
    have heq : alternateKey key = packGroups (ternaryOption firstStage true x) := by
      dsimp [alternateKey, key]
      rw [unpack_packGroups, Equiv.symm_apply_apply]
    exact ⟨true, heq ▸ h⟩

/-- It suffices to cover the nonexceptional outputs of either first-stage option. -/
def SuffixCover (buckets : Array (List (BitVec 48))) : Prop :=
  ∀ a b : BitVec 24, a.cpop.toNat = 8 → b.cpop.toNat = 8 → a &&& b = 0 →
    ∀ choice,
      let next := ternaryOption firstStage choice (a, b)
      exceptionKey buckets (packGroups next) = false →
      Routes ((firstStages.drop 1).map ternaryOption) next groupTarget

theorem firstCover_of_suffixCover (buckets : Array (List (BitVec 48)))
    (checked : ∀ i < 128, checkExceptionBucket buckets i = true)
    (cover : SuffixCover buckets) : FirstCover := by
  intro a b ha hb hab
  have he : firstStages = firstStage :: firstStages.drop 1 := rfl
  rw [he, List.map_cons]
  obtain ⟨choice, h⟩ := either_option_hits_suffix buckets checked (a, b)
  exact ⟨choice, cover a b ha hb hab choice h⟩

end Rubik.Cube.Slotnet59
