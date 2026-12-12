module

public import Rubik.Slotnet61LookaheadPacketUse
public import Rubik.Slotnet61LookaheadCount
public import Rubik.Slotnet61LookaheadReplay
import Mathlib.Tactic

/-! A finisher decision is a Boolean function of its eight incoming wires.
Interpret the same short formula on all lanes and check the decoded word in Lean. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.Finisher

open Network Rubik.PackedDigits

/-- A clause is a list of required wire values. -/
abbrev Clause := List (Nat × Bool)

/-- A decision is a disjunction of clauses, with optional output negation. -/
structure Rule where
  invert : Bool
  clauses : List Clause

abbrev Circuit := List Rule

def Clause.plane (c : Clause) (full : Nat) (wires : List Nat) : Nat :=
  c.foldl (fun acc (wire, value) =>
    acc &&& (if value then wires[wire]?.getD 0 else full ^^^ wires[wire]?.getD 0)) full

def Rule.plane (r : Rule) (full : Nat) (wires : List Nat) : Nat :=
  let data := r.clauses.foldl (fun acc c => acc ||| c.plane full wires) 0
  if r.invert then full ^^^ data else data

/-- Evaluate packed naturals before passing the whole list to a consumer. -/
def collect {α β : Type} (f : α → Nat) : List α → (List Nat → β) → β
  | [], k => k []
  | a :: as, k => forceNat (f a) fun n => collect f as fun ns => k (n :: ns)

theorem collect_eq {α β : Type} (f : α → Nat) (xs : List α) (k : List Nat → β) :
    collect f xs k = k (xs.map f) := by
  induction xs generalizing k with
  | nil => rfl
  | cons a as ih => rw [collect, forceNat_eq, ih, List.map_cons]

def Circuit.withWord {α : Type} (c : Circuit) (width input : Nat) (k : List Nat → α) : α :=
  forceNat input fun bits =>
  forceNat (2 ^ width) fun radix =>
    collect (fun i => (bits >>> (i * width)) % radix) (List.range 8) fun wires =>
      collect (fun r => Rule.plane r (radix - 1) wires) c k

def Circuit.word (c : Circuit) (width input : Nat) : List Nat :=
  c.withWord width input id

theorem Circuit.withWord_eq {α : Type} (c : Circuit) (width input : Nat) (k : List Nat → α) :
    c.withWord width input k = k (c.word width input) := by
  simp only [Circuit.word, Circuit.withWord, forceNat_eq, collect_eq, id_eq]

theorem Circuit.word_length (c : Circuit) (width input : Nat) :
    (c.word width input).length = c.length := by
  simp only [Circuit.word, Circuit.withWord, forceNat_eq, collect_eq, List.length_map, id_eq]

def measurements (width : Nat) (requests : List (Nat × Bool)) (acts : List Nat) : List Nat :=
  requests.map fun (i, flip) => packetBranchCount width (acts[i]?.getD 0) flip

theorem measurement_eq {width : Nat} {requests : List (Nat × Bool)} {acts counts : List Nat}
    (h : measurements width requests acts = counts) (j : Nat) {i n : Nat} {flip : Bool}
    (hi : requests[j]? = some (i, flip)) (hn : counts[j]? = some n) :
    packetBranchCount width (acts[i]?.getD 0) flip = n := by
  have hh := congrArg (fun xs : List Nat => xs[j]?.getD 0) h
  simpa only [measurements, List.getElem?_map, hi, hn, Option.map_some, Option.getD_some] using hh

/-- Share the input and decoded word between replay and the requested counts. -/
def check (c : Circuit) (width : Nat) (stages : List (SwapOptions 8)) (input result : Nat)
    (requests : List (Nat × Bool)) (counts : List Nat) : Bool :=
  forceNat input fun bits =>
    c.withWord width bits fun acts =>
      (runPackedStrict width stages acts bits == result) &&
        (measurements width requests acts == counts)

theorem check_sound {c : Circuit} {width : Nat} {stages : List (SwapOptions 8)}
    {input result : Nat} {requests : List (Nat × Bool)} {counts : List Nat}
    (h : check c width stages input result requests counts = true) :
    runPacked width stages (c.word width input) input = result ∧
      measurements width requests (c.word width input) = counts := by
  simpa only [check, forceNat_eq, Circuit.withWord_eq, runPackedStrict_eq, Bool.and_eq_true,
    beq_iff_eq] using h

/-- A finisher sorts each lane independently. -/
def Sorts (width : Nat) (stages : List (SwapOptions 8)) (acts : List Nat) (input : Nat) : Prop :=
  ∀ x : Fin width,
    eval colorSwap (chosenSwaps stages (laneWord acts x.val)) (readLane width x.val input) =
      fun i => decide (i.val < 4)

theorem sorts_of_packed {width : Nat} {stages : List (SwapOptions 8)} {acts : List Nat} {input : Nat}
    (h : runPacked width stages acts input =
      targetPlanes width (fun i : Fin 8 => decide (i.val < 4))) : Sorts width stages acts input := by
  intro x
  unfold laneWord
  rw [← readLane_runPacked x.isLt, h, readLane_targetPlanes x.isLt]

/-- Complementing a palette flips the last two switches of its finisher. -/
def mirror (width : Nat) (acts : List Nat) : List Nat :=
  acts.take 5 ++ (acts.drop 5).map fun bits => bits ^^^ (2 ^ width - 1)

theorem mirror_length (width : Nat) (acts : List Nat) :
    (mirror width acts).length = acts.length := by
  simp only [mirror, List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

theorem measurements_mirror (width : Nat) {acts : List Nat} (hl : acts.length = 7)
    {requests : List (Nat × Bool)} (h : requests.all (fun r => r.1 < 5) = true) :
    measurements width requests (mirror width acts) = measurements width requests acts := by
  apply List.map_congr_left
  rintro ⟨i, flip⟩ hi
  have hi' : i < 5 := of_decide_eq_true (List.all_eq_true.mp h _ hi)
  have ht : i < (acts.take 5).length := by simp [hl, hi']
  simp only [mirror, List.getElem?_append_left ht, List.getElem?_take, hi', ite_true]

def opposite (j : Fin paletteSize) : Fin paletteSize := j.rev

set_option maxRecDepth 32768 in
theorem opposite_bit (j : Fin paletteSize) (k : Fin 8) :
    (paletteMask (opposite j).val).getLsbD k.val = !(paletteMask j.val).getLsbD k.val := by
  revert j k
  decide +kernel

private def lastPerm (g : Fin 3) (a b : Bool) :=
  wirePermutation (chosenSwaps ((refinedFinish g).drop 5) [a,b])

/-- Of the four possible endings, opposite corners of the square send
complementary sets of wires to the first four outputs. -/
private theorem lastPerm_flip (g : Fin 3) (a b : Bool) (i : Fin 8) :
    decide ((lastPerm g (!a) (!b) i).val < 4) = !decide ((lastPerm g a b i).val < 4) := by
  revert g a b i
  decide +kernel

private theorem split_eval (g : Fin 3) (front : List Bool) (hf : front.length = 5)
    (a b : Bool) (q : Fin 8 → Bool) :
    eval colorSwap (chosenSwaps (refinedFinish g) (front ++ [a,b])) q =
      eval colorSwap (chosenSwaps ((refinedFinish g).take 5) front) q ∘ (lastPerm g a b).symm := by
  have hl : ((refinedFinish g).take 5).length = front.length := by
    rw [hf]
    fin_cases g <;> decide
  conv => lhs; rw [← List.take_append_drop 5 (refinedFinish g)]
  rw [chosenSwaps, List.zipWith_append hl, List.flatten_append, eval_append, Equiv.Perm.mul_apply,
    colorSwap_word]
  rfl

theorem Sorts.mirror {width : Nat} {g : Fin 3} {acts : List Nat} {input other : Nat}
    (h : Sorts width (refinedFinish g) acts input) (hl : acts.length = 7)
    (ho : ∀ x : Fin width, readLane (n := 8) width x.val other =
      Bool.not ∘ readLane width x.val input) :
    Sorts width (refinedFinish g) (Finisher.mirror width acts) other := by
  intro x
  have hf : (laneWord (acts.take 5) x.val).length = 5 := by simp [laneWord, hl]
  have ht : (acts.drop 5).length = 2 := by simp [hl]
  obtain ⟨a,b,hab⟩ := List.length_eq_two.mp ht
  have hx := h x
  have he : laneWord acts x.val = laneWord (acts.take 5) x.val ++ [a.testBit x.val, b.testBit x.val] := by
    conv => lhs; rw [← List.take_append_drop 5 acts]
    rw [hab, laneWord, List.map_append]
    rfl
  rw [he, split_eval _ _ hf] at hx
  have hm : laneWord (Finisher.mirror width acts) x.val =
      laneWord (acts.take 5) x.val ++ [!a.testBit x.val, !b.testBit x.val] := by
    simp [Finisher.mirror, hab, laneWord, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, x.isLt]
  rw [hm, split_eval _ _ hf, ho x, eval_flags]
  funext i
  let p := lastPerm g (a.testBit x.val) (b.testBit x.val)
  let q := lastPerm g (!a.testBit x.val) (!b.testBit x.val)
  obtain ⟨k, rfl⟩ := q.surjective i
  have hk := congrFun hx (p k)
  simp only [Function.comp_apply, p, Equiv.symm_apply_apply] at hk
  simp only [Function.comp_apply, q, Equiv.symm_apply_apply, hk, lastPerm_flip]

end Rubik.Cube.Slotnet61.Lookahead.Finisher
