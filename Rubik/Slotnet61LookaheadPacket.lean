module

public import Rubik.Slotnet61LookaheadIndex
public import Rubik.Slotnet61LookaheadSplitter
public import Rubik.Slotnet61LookaheadPacked
public import Lean.Elab.Term.TermElabM
public import Lean.Meta.AppBuilder
meta import Lean
import Mathlib.Tactic

/-! Read route witnesses as literals. The kernel checks both their action
on all indexed colorings and their rare-branch counts. -/

public meta section

open Lean Elab Term Meta

def packetNat (data : ByteArray) (offset fuel count : Nat) : Nat :=
  match fuel with
  | 0 => (List.range count).foldr (fun i acc => data[offset + i]!.toNat + (acc <<< 8)) 0
  | fuel + 1 =>
    if count ≤ 16 then packetNat data offset 0 count
    else
      let lower := count / 2
      packetNat data offset fuel lower |||
        (packetNat data (offset + lower) fuel (count - lower) <<< (8 * lower))

syntax (name := choicePacket) "choice_packet% " str num num : term

@[term_elab choicePacket] unsafe def elabChoicePacket : TermElab := fun stx _ => withoutExporting do
  let `(choice_packet% $path:str $size:num $stages:num) := stx | throwUnsupportedSyntax
  let data ← IO.FS.readBinFile path.getString
  let bytes := (size.getNat + 7) / 8
  unless data.size == bytes * stages.getNat do
    throwError "Incorrect size for the choice packet {path.getString}"
  mkListLit (mkConst ``Nat) ((List.range stages.getNat).map fun j =>
    mkNatLit (packetNat data (j * bytes) 32 bytes))

private def dilationByte (width value : Nat) : Nat :=
  (List.range 8).foldl (fun bits i =>
    if value.testBit i then bits ||| (1 <<< (width * i)) else bits) 0

private def readSpaced (table : Array Nat) (data : ByteArray) (gap offset : Nat) :
    (fuel count : Nat) → Nat
  | 0, count =>
    (List.range count).foldr (fun i acc => table[data[offset+i]!.toNat]! ||| (acc <<< gap)) 0
  | fuel + 1, count =>
    if count ≤ 16 then readSpaced table data gap offset 0 count
    else
      let lo := count / 2
      readSpaced table data gap offset fuel lo |||
        (readSpaced table data gap (offset + lo) fuel (count - lo) <<< (gap * lo))

/-- Read packed Boolean masks and place their bits at fixed radix intervals. -/
syntax (name := maskPacket) "spaced_mask_packet% " str num num num : term

@[term_elab maskPacket] unsafe def elabMaskPacket : TermElab := fun stx _ => withoutExporting do
  let `(spaced_mask_packet% $path:str $lanes:num $width:num $masks:num) := stx |
    throwUnsupportedSyntax
  let data ← IO.FS.readBinFile path.getString
  let bytes := (lanes.getNat + 7) / 8
  unless data.size == bytes * masks.getNat do
    throwError "Incorrect byte count for the mask packet {path.getString}"
  let table := (List.range 256).toArray.map (dilationByte width.getNat)
  mkListLit (mkConst ``Nat) ((List.range masks.getNat).map fun j =>
    mkNatLit (readSpaced table data (8 * width.getNat) (j * bytes) 32 bytes))


end

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network TwoOptionNetwork PackedChoose

def firstPacketSize : Nat := 735471
def secondPacketSize : Nat := 900900
def coarseSecondSize : Nat := 12870
def paletteSize : Nat := 70

def liftSwaps {n m : Nat} (embed : Fin n → Fin m) (ss : List (SwapOptions n)) :
    List (SwapOptions m) :=
  ss.map fun stage active => (stage active).map fun (a, b) => (embed a, embed b)

def firstPacketStages : List (SwapOptions 24) :=
  refinedSplit24 ++ liftSwaps (Fin.castAdd 16) (refinedFinish 0)

def secondPacketStages : List (SwapOptions 16) :=
  refinedSplit16 ++ liftSwaps (Fin.castAdd 8) (refinedFinish 1) ++ liftSwaps (Fin.natAdd 8) (refinedFinish 2)

def encodePlanes {n : Nat} (width : Nat) (p : Fin n → Nat) : Nat :=
  (List.finRange n).foldr (fun i acc => placeBlock width i.val (p i) ||| acc) 0

theorem readLane_encodePlanes {n width lane : Nat} (hi : lane < width) (p : Fin n → Nat) :
    readLane width lane (encodePlanes width p) = fun i => (p i).testBit lane := by
  funext i
  change ((List.finRange n).foldr (fun j acc => placeBlock width j.val (p j) ||| acc) 0).testBit
    (i.val * width + lane) = (p i).testBit lane
  have h (l : List (Fin n)) :
      (l.foldr (fun j acc => placeBlock width j.val (p j) ||| acc) 0).testBit (i.val * width + lane) =
        if i ∈ l then (p i).testBit lane else false := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.foldr_cons, Nat.testBit_or, placeBlock_testBit hi, ih, List.mem_cons]
      by_cases he : j = i
      · subst j
        simp
      · have hne : j.val ≠ i.val := fun hf => he (Fin.ext hf)
        simp only [hne, ite_false, Bool.false_or, Ne.symm he, false_or]
  rw [h, if_pos (List.mem_finRange i)]

def targetPlanes {n : Nat} (size : Nat) (flag : Fin n → Bool) : Nat :=
  encodePlanes size (fun i => if flag i then 2 ^ size - 1 else 0)

theorem readLane_targetPlanes {n size lane : Nat} (h : lane < size) (flag : Fin n → Bool) :
    readLane size lane (targetPlanes size flag) = flag := by
  rw [targetPlanes, readLane_encodePlanes h]
  exact funext fun i => stripe_bit h (flag i)

def paletteMask (j : Nat) : BitVec 8 := unrankBits 8 4 j

def firstInitial (j : Nat) (flag : Fin 3 → Bool) : Nat :=
  encodePlanes (n := 24) firstPacketSize fun wire =>
    scatterPlane (fun k => if (paletteMask j).getLsbD k then flag 0 else flag 1)
      (fun _ => flag 2) 24 8 wire.val

def secondInitial (j : Nat) (flag : Fin 4 → Bool) : Nat :=
  encodePlanes (n := 16) secondPacketSize fun wire =>
    (List.range paletteSize).foldr (fun k acc =>
      placeBlock coarseSecondSize k
        (scatterPlane (fun i => if (paletteMask j).getLsbD i then flag 0 else flag 1)
          (fun i => if (paletteMask k).getLsbD i then flag 2 else flag 3) 16 8 wire.val) ||| acc) 0

def firstFlags : List (Fin 3 → Bool) := [(· < 2), (· == 0)]
def secondFlags : List (Fin 4 → Bool) := [(· < 2), (· == 0), (· == 2)]

def packetCheck {n c : Nat} (stages : List (SwapOptions n)) (size : Nat)
    (flags : List (Fin c → Bool)) (input : (Fin c → Bool) → Nat) (target : Fin n → Fin c)
    (acts : List Nat) : Bool :=
  (acts.length == stages.length) && flags.all fun flag =>
    runPacked size stages acts (input flag) == targetPlanes size (flag ∘ target)

theorem packetCheck_sound {n c : Nat} {stages : List (SwapOptions n)} {size : Nat}
    {flags : List (Fin c → Bool)} {input : (Fin c → Bool) → Nat} {target : Fin n → Fin c}
    {acts : List Nat} (h : packetCheck stages size flags input target acts = true) (i : Fin size)
    (flag : Fin c → Bool) (hf : flag ∈ flags) :
    eval colorSwap (chosenSwaps stages (acts.map fun b => b.testBit i.val))
      (readLane size i.val (input flag)) = flag ∘ target := by
  rw [← readLane_runPacked i.isLt]
  have he := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 flag hf)
  rw [he, readLane_targetPlanes i.isLt]

def firstPacketTarget (wire : Fin 24) : Fin 3 :=
  if wire.val < 4 then 0 else if wire.val < 8 then 1 else 2

def secondPacketTarget (wire : Fin 16) : Fin 4 := ⟨wire.val / 4, by omega⟩

def firstPacketCheck (j : Nat) (acts : List Nat) : Bool :=
  packetCheck firstPacketStages firstPacketSize firstFlags (firstInitial j) firstPacketTarget acts

def secondPacketCheck (j : Nat) (acts : List Nat) : Bool :=
  packetCheck secondPacketStages secondPacketSize secondFlags (secondInitial j) secondPacketTarget acts


theorem firstPacketCheck_intro {j : Nat} {acts : List Nat} (len : acts.length = 31)
    (a : runPacked firstPacketSize firstPacketStages acts (firstInitial j (fun i => i < 2)) =
      targetPlanes firstPacketSize ((fun i => i < 2) ∘ firstPacketTarget))
    (b : runPacked firstPacketSize firstPacketStages acts (firstInitial j (fun i => i == 0)) =
      targetPlanes firstPacketSize ((fun i => i == 0) ∘ firstPacketTarget)) :
    firstPacketCheck j acts = true := by
  have hlen : firstPacketStages.length = 31 := by decide
  unfold firstPacketCheck packetCheck
  rw [len, hlen]
  simp only [firstFlags, List.all_cons, List.all_nil, a, b, beq_self_eq_true, Bool.true_and]

theorem secondPacketCheck_intro {j : Nat} {acts : List Nat} (len : acts.length = 30)
    (a : runPacked secondPacketSize secondPacketStages acts (secondInitial j (fun i => i < 2)) =
      targetPlanes secondPacketSize ((fun i => i < 2) ∘ secondPacketTarget))
    (b : runPacked secondPacketSize secondPacketStages acts (secondInitial j (fun i => i == 0)) =
      targetPlanes secondPacketSize ((fun i => i == 0) ∘ secondPacketTarget))
    (c : runPacked secondPacketSize secondPacketStages acts (secondInitial j (fun i => i == 2)) =
      targetPlanes secondPacketSize ((fun i => i == 2) ∘ secondPacketTarget)) :
    secondPacketCheck j acts = true := by
  have hlen : secondPacketStages.length = 30 := by decide
  unfold secondPacketCheck packetCheck
  rw [len, hlen]
  simp only [secondFlags, List.all_cons, List.all_nil, a, b, c, beq_self_eq_true, Bool.true_and]

end Rubik.Cube.Slotnet61.Lookahead
