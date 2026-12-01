module

public import Rubik.Slotnet61ChoiceWords
public import Rubik.PackedChoosePlane
import Mathlib.Tactic

/-! Replay a table of switch words across a block of inputs. A natural
number stores one bit per input rather than one number per input. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network

/-- Choose each input's bit from the activated or inactive branch. -/
def selectPlane (activation inactive active : Nat) : Nat :=
  inactive ^^^ (activation &&& (inactive ^^^ active))

theorem testBit_selectPlane (activation inactive active i : Nat) :
    (selectPlane activation inactive active).testBit i =
      if activation.testBit i then active.testBit i else inactive.testBit i := by
  simp only [selectPlane, Nat.testBit_xor, Nat.testBit_and]
  cases activation.testBit i <;> cases inactive.testBit i <;> cases active.testBit i <;> rfl

def actPlane {n : Nat} (stage : SwapOptions n) (activation : Nat) (data : Fin n → Nat) :
    Fin n → Nat :=
  let inactive := eval colorSwap (stage false) data
  let active := eval colorSwap (stage true) data
  fun wire => selectPlane activation (inactive wire) (active wire)

theorem testBit_actPlane {n : Nat} (stage : SwapOptions n) (activation : Nat)
    (data : Fin n → Nat) (i : Nat) :
    (fun wire => (actPlane stage activation data wire).testBit i) =
      eval colorSwap (stage (activation.testBit i)) (fun wire => (data wire).testBit i) := by
  funext wire
  simp only [actPlane, testBit_selectPlane, colorSwap_word, Function.comp_apply]
  cases activation.testBit i <;> rfl

/-- Replay all the decisions on the bitplanes of an input family. -/
def runPlanes {n : Nat} : List (SwapOptions n) → List Nat → (Fin n → Nat) → Fin n → Nat
  | stage :: stages, activation :: activations, data =>
    runPlanes stages activations (actPlane stage activation data)
  | _, _, data => data

theorem testBit_runPlanes {n : Nat} (stages : List (SwapOptions n)) (activations : List Nat)
    (data : Fin n → Nat) (i : Nat) :
    (fun wire => (runPlanes stages activations data wire).testBit i) =
      eval colorSwap (chosenSwaps stages (activations.map fun b => b.testBit i))
        (fun wire => (data wire).testBit i) := by
  induction stages generalizing activations data with
  | nil => rfl
  | cons stage stages ih =>
    cases activations with
    | nil => rfl
    | cons activation activations =>
      rw [runPlanes, ih, List.map_cons, eval_chosenSwaps_cons, testBit_actPlane]

/-- Check one transition against a supplied frame. Each frame can be linked
by an independent kernel equality, keeping the intermediate bitplanes shared. -/
def frameCheck {n : Nat} (stage : SwapOptions n) (activation : Nat)
    (before after : Fin n → Nat) : Bool :=
  (List.finRange n).all fun wire => actPlane stage activation before wire == after wire

theorem frameCheck_sound {n : Nat} (stage : SwapOptions n) (activation : Nat)
    (before after : Fin n → Nat) (h : frameCheck stage activation before after = true) :
    actPlane stage activation before = after := by
  funext wire
  exact beq_iff_eq.mp (List.all_eq_true.mp h wire (List.mem_finRange wire))

def traceCheck {n : Nat} : List (SwapOptions n) → List Nat →
    (Fin n → Nat) → List (Fin n → Nat) → (Fin n → Nat) → Bool
  | [], [], before, [], after =>
    (List.finRange n).all fun wire => before wire == after wire
  | stage :: stages, act :: acts, before, frame :: frames, after =>
    frameCheck stage act before frame && traceCheck stages acts frame frames after
  | _, _, _, _, _ => false

theorem traceCheck_sound {n : Nat} (stages : List (SwapOptions n)) (acts : List Nat)
    (before : Fin n → Nat) (frames : List (Fin n → Nat)) (after : Fin n → Nat)
    (h : traceCheck stages acts before frames after = true) :
    runPlanes stages acts before = after := by
  induction stages generalizing acts before frames with
  | nil =>
    cases acts <;> cases frames <;> simp only [traceCheck, Bool.false_eq_true] at h
    funext wire
    exact beq_iff_eq.mp (List.all_eq_true.mp h wire (List.mem_finRange wire))
  | cons stage stages ih =>
    cases acts <;> cases frames <;> simp only [traceCheck, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [runPlanes, frameCheck_sound _ _ _ _ h.1]
    exact ih _ _ _ h.2

/-- A compact table passes if all its lanes finish with the desired
wire pattern. Higher bits serve as padding and never affect a lane. -/
def planesCheck {n : Nat} (stages : List (SwapOptions n)) (activations : List Nat)
    (size : Nat) (data : Fin n → Nat) (target : Fin n → Bool) : Bool :=
  let endPlanes := runPlanes stages activations data
  let used := (1 <<< size) - 1
  (List.finRange n).all fun wire =>
    (endPlanes wire &&& used) == if target wire then used else 0

theorem planesCheck_sound {n : Nat} (stages : List (SwapOptions n)) (activations : List Nat)
    (size : Nat) (data : Fin n → Nat) (target : Fin n → Bool)
    (h : planesCheck stages activations size data target = true) (i : Fin size) :
    eval colorSwap (chosenSwaps stages (activations.map fun b => b.testBit i.val))
      (fun wire => (data wire).testBit i.val) = target := by
  rw [← testBit_runPlanes]
  funext wire
  have hw := beq_iff_eq.mp (List.all_eq_true.mp h wire (List.mem_finRange wire))
  have he := congrArg (fun data : Nat => data.testBit i.val) hw
  simp only [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt, Bool.and_true] at he
  cases hw : target wire <;> simpa only [hw, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
    Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt] using he

/-- Count a selected branch, ignoring padding at the end of a block. -/
def branchCount (size depth data : Nat) (complement : Bool) : Nat :=
  let used := 2 ^ size - 1
  bitmapCard depth ((data ^^^ (if complement then used else 0)) &&& used)

theorem branchCount_eq_card {size depth : Nat} (hsize : size ≤ 2 ^ depth) (data : Nat)
    (complement : Bool) :
    branchCount size depth data complement =
      (Finset.univ.filter fun i : Fin size => data.testBit i.val ^^ complement).card := by
  unfold branchCount
  rw [bitmapCard_eq_card]
  have hbit (i : ℕ) :
      ((data ^^^ (if complement then 2 ^ size - 1 else 0)) &&& (2 ^ size - 1)).testBit i =
        (decide (i < size) && (data.testBit i ^^ complement)) := by
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < size
    · cases complement <;> simp [hi]
    · simp [hi]
  symm
  apply Finset.card_bij (fun (i : Fin size) _ => (i.castLE hsize))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hbit]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true i.isLt, hi⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (fun j : Fin (2 ^ depth) => j.val) hij)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbit, Bool.and_eq_true,
      decide_eq_true_eq] at hj
    exact ⟨⟨j.val, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.ext rfl⟩

end Rubik.Cube.Slotnet61.Lookahead
