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

end Rubik.Cube.Slotnet61.Lookahead.Finisher
