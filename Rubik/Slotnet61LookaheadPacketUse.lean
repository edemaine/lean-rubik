module

public import Rubik.Slotnet61LookaheadDomains
import Mathlib.Tactic

/-! A successful packet replays on the colorings named by its lane indices. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead

open Network PackedChoose TwoOptionNetwork

def firstCode (c : Color) : Fin 3 := if c = 0 then 0 else if c = 1 then 1 else 2
def secondCode (c : Color) : Fin 4 := Fin.ofNat _ (c.val - 2)

theorem tail_colors (q : RightColoring) (i : Fin 16) : 2 ≤ (q.val i).val := by
  obtain ⟨p, hp⟩ := q.property
  rw [hp, Function.comp_apply]
  exact (by decide : ∀ j : Fin 16, 2 ≤ (tailTarget j).val) (p i)

theorem firstCode_tail (q : RightColoring) (i : Fin 16) : firstCode (q.val i) = 2 := by
  have h := tail_colors q i
  have h0 : q.val i ≠ 0 := by intro he; rw [he] at h; contradiction
  have h1 : q.val i ≠ 1 := by intro he; rw [he] at h; contradiction
  simp [firstCode, h0, h1]

theorem readLane_firstInitial (key : FirstKey) (q : RightColoring) (flag : Fin 3 → Bool) :
    readLane firstPacketSize key.2.val (firstInitial key.1.val flag) =
      flag ∘ firstCode ∘ (firstDomain (key, q)).val := by
  rw [firstInitial, readLane_encodePlanes key.2.isLt, firstDomain_def]
  funext i
  let r := key.2.cast firstPacketSize_eq
  let m := unrank 24 8 r
  change (scatterPlane _ _ 24 8 i.val).testBit r.val = flag (firstCode
    ((ordinalColoring r (paletteOrdinal (by decide : (0 : Color) ≠ 1) key.1, q)).val i))
  rw [scatterPlane_unrank _ _ r i, ordinalColoring_apply,
    ← orderedWires_scatter (n := 8) (m := 16) m _ _ i]
  cases orderedWires (n := 8) (m := 16) m i with
  | inl j =>
    simp only [Sum.elim_inl, paletteOrdinal_apply]
    split <;> rfl
  | inr j => simp [firstCode_tail]

theorem readStack (width count : Nat) (data : Nat → Nat) (j : Fin count) (i : Fin width) :
    ((List.range count).foldr (fun k acc => placeBlock width k (data k) ||| acc) 0).testBit
      (i.val + width * j.val) = (data j.val).testBit i.val := by
  rw [Nat.add_comm, Nat.mul_comm width]
  have h (l : List Nat) :
    (l.foldr (fun k acc => placeBlock width k (data k) ||| acc) 0).testBit (j.val * width + i.val) =
      if j.val ∈ l then (data j.val).testBit i.val else false := by
    induction l with
    | nil => simp
    | cons k l ih =>
      simp only [List.foldr_cons, Nat.testBit_or, placeBlock_testBit i.isLt, ih, List.mem_cons]
      by_cases he : k = j.val
      · subst k
        by_cases hm : j.val ∈ l <;> simp [hm]
      · simp [he, Ne.symm he]
  rw [h, ite_eq_left (List.mem_range.mpr j.isLt)]

theorem readLane_secondInitial (key : SecondKey) (flag : Fin 4 → Bool) :
    readLane secondPacketSize key.2.val (secondInitial key.1.val flag) =
      flag ∘ secondCode ∘ (secondDomain key).val := by
  obtain ⟨⟨z, x⟩, hx⟩ := secondLanes.surjective key.2
  rcases key with ⟨j, y⟩
  dsimp only at hx
  subst y
  rw [secondInitial, readLane_encodePlanes (secondLanes (z, x)).isLt, secondDomain_def]
  funext i
  rw [show (secondLanes (z, x)).val = x.val + coarseSecondSize * z.val from rfl,
    readStack coarseSecondSize paletteSize _ z x]
  let r := x.cast coarseSecondSize_eq
  let m := unrank 16 8 r
  change (scatterPlane _ _ 16 8 i.val).testBit r.val = flag (secondCode
    ((ordinalColoring r (paletteOrdinal (by decide : (2 : Color) ≠ 3) j,
      paletteOrdinal (by decide : (4 : Color) ≠ 5) z)).val i))
  rw [scatterPlane_unrank _ _ r i, ordinalColoring_apply,
    ← orderedWires_scatter (n := 8) (m := 8) m _ _ i]
  cases orderedWires (n := 8) (m := 8) m i with
  | inl k =>
    simp only [Sum.elim_inl, paletteOrdinal_apply]
    split <;> rfl
  | inr k =>
    simp only [Sum.elim_inr, paletteOrdinal_apply]
    split <;> rfl

def laneWord (acts : List Nat) (i : Nat) : List Bool := acts.map fun b => b.testBit i

theorem eval_flags {n : Nat} {A B : Type} (f : A → B) (x : Fin n → A)
    (s : List (Fin n × Fin n)) :
    eval colorSwap s (f ∘ x) = f ∘ eval colorSwap s x := by
  rw [colorSwap_word, colorSwap_word]
  rfl

theorem firstPacket_coded (key : FirstKey) (q : RightColoring) {acts : List Nat}
    (h : firstPacketCheck key.1.val acts = true) :
    firstCode ∘ eval colorSwap (chosenSwaps firstPacketStages (laneWord acts key.2.val))
      (firstDomain (key, q)).val = firstPacketTarget := by
  have hl (flag : Fin 3 → Bool) (hf : flag ∈ firstFlags) :=
    packetCheck_sound h key.2 flag hf
  simp only [readLane_firstInitial key q, eval_flags] at hl
  have h₁ := hl (fun i : Fin 3 => i < 2) (by simp [firstFlags])
  have h₂ := hl (fun i : Fin 3 => i == 0) (by simp [firstFlags])
  funext i
  have discr : ∀ a b : Fin 3, (decide (a < 2) : Bool) = decide (b < 2) →
      (a == 0) = (b == 0) → a = b := by decide
  exact discr _ _ (congrFun h₁ i) (congrFun h₂ i)

theorem secondPacket_sorts (key : SecondKey) {acts : List Nat}
    (h : secondPacketCheck key.1.val acts = true) :
    eval colorSwap (chosenSwaps secondPacketStages (laneWord acts key.2.val))
      (secondDomain key).val = tailTarget := by
  let c := eval colorSwap (chosenSwaps secondPacketStages (laneWord acts key.2.val))
    (secondDomain key).val
  have hc : ∀ i, 2 ≤ (c i).val := by
    rw [show c = eval colorSwap (chosenSwaps secondPacketStages (laneWord acts key.2.val))
      (secondDomain key).val from rfl, colorSwap_word]
    exact fun _ => tail_colors _ _
  have hl (flag : Fin 4 → Bool) (hf : flag ∈ secondFlags) :=
    packetCheck_sound h key.2 flag hf
  simp only [readLane_secondInitial key, eval_flags] at hl
  have h₁ := hl (fun i : Fin 4 => i < 2) (by simp [secondFlags])
  have h₂ := hl (fun i : Fin 4 => i == 0) (by simp [secondFlags])
  have h₃ := hl (fun i : Fin 4 => i == 2) (by simp [secondFlags])
  have discr : ∀ a b : Fin 4, (decide (a < 2) : Bool) = decide (b < 2) →
      (a == 0) = (b == 0) → (a == 2) = (b == 2) → a = b := by decide
  have target : secondCode ∘ tailTarget = secondPacketTarget := by
    funext i
    fin_cases i <;> decide
  have inj : ∀ a b : Color, 2 ≤ a.val → 2 ≤ b.val → secondCode a = secondCode b → a = b := by decide
  funext i
  apply inj _ _ (hc i) (tail_colors referenceTail i)
  change secondCode (c i) = secondCode (tailTarget i)
  rw [show secondCode (tailTarget i) = secondPacketTarget i from congrFun target i]
  exact discr _ _ (congrFun h₁ i) (congrFun h₂ i) (congrFun h₃ i)

end Rubik.Cube.Slotnet61.Lookahead
