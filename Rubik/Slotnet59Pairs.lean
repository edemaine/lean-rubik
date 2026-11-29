module

public import Rubik.Slotnet59Data
public import Rubik.TwoOptionNetwork
import Mathlib.Tactic

/-! The last three phases each separate the two colors of one eight-wire group. -/

@[expose] public section

namespace Rubik.Cube.Slotnet59

open Network TwoOptionNetwork

/-- The first 38 stages separate the three groups. Each group then has seven stages. -/
def pairStages (group : Fin 3) : List OneTurnStage :=
  (stages.drop (38 + 7 * group.val)).take 7

theorem pairStages_length (group : Fin 3) : (pairStages group).length = 7 := by
  fin_cases group <;> decide

def optionSwaps (stage : OneTurnStage) (b : Bool) : List (Fin 24 × Fin 24) :=
  (if b then stage.cyclesOn else stage.cyclesOff).flatMap OneTurnStage.cycleSwaps

def binaryOption (stage : OneTurnStage) (b : Bool) : Equiv.Perm (BitVec 24) :=
  eval bitSwap (optionSwaps stage b)

def colorOption {C : Type*} (stage : OneTurnStage) (b : Bool) : Equiv.Perm (Fin 24 → C) :=
  eval colorSwap (optionSwaps stage b)

theorem colorOption_action {C : Type*} (stage : OneTurnStage) (b : Bool) (q : Fin 24 → C) :
    colorOption stage b q = q ∘ (stage.wirePerm b).symm :=
  colorSwap_word (optionSwaps stage b) q

def groupMask (group : Fin 3) (pattern : BitVec 8) : BitVec 24 :=
  BitVec.ofNat 24 (pattern.toNat <<< (8 * group.val))

def checkPair (group : Fin 3) : Bool :=
  let goal := groupMask group 15
  let inputs := predecessors ((pairStages group).map binaryOption) goal
  (List.range 256).all fun n =>
    let x := BitVec.ofNat 8 n
    x.cpop.toNat != 4 || inputs.contains (groupMask group x)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem pair_checked (group : Fin 3) : checkPair group = true := by
  fin_cases group <;> decide +kernel

/-- Every placement of four marked stickers inside one eight-wire group routes
to the first four wires of the group. -/
theorem pair_routes (group : Fin 3) (x : BitVec 8) (hx : x.cpop.toNat = 4) :
    Routes ((pairStages group).map binaryOption) (groupMask group x) (groupMask group 15) := by
  have h := List.all_eq_true.mp (pair_checked group) x.toNat (List.mem_range.mpr x.isLt)
  simpa [hx, List.contains_eq_mem, mem_predecessors] using h

theorem pair_routes_coloring {C : Type*} (group : Fin 3) (flag : C → Bool) (input : Fin 24 → C)
    (x : BitVec 8) (hx : x.cpop.toNat = 4)
    (hinput : pack (flag ∘ input) = groupMask group x) :
    ∃ result, Routes ((pairStages group).map colorOption) input result ∧
      pack (flag ∘ result) = groupMask group 15 := by
  apply Routes.lift colorOption binaryOption (fun q => pack (flag ∘ q))
    (fun stage b q => by
      simpa only [colorOption, binaryOption] using packing_commutes flag (optionSwaps stage b) q)
  rw [hinput]
  exact pair_routes group x hx

/-- Test whether a wire is in this phase's group of eight. -/
def inGroup (group : Fin 3) (i : Fin 24) : Bool :=
  i.val / 8 == group.val

private def checkGroupSupport (group : Fin 3) : Bool :=
  (pairStages group).all fun stage =>
    [false, true].all fun b =>
      (List.finRange 24).all fun i => inGroup group i || stage.wirePerm b i == i

set_option maxRecDepth 8192 in
private theorem groupSupport_checked (group : Fin 3) : checkGroupSupport group = true := by
  fin_cases group <;> decide +kernel

theorem pair_stage_fixes (group : Fin 3) {stage : OneTurnStage} (hs : stage ∈ pairStages group)
    (b : Bool) {i : Fin 24} (hi : inGroup group i = false) : stage.wirePerm b i = i := by
  have hm : b ∈ [false, true] := by cases b <;> simp
  have hb := List.all_eq_true.mp (List.all_eq_true.mp (groupSupport_checked group) stage hs) b hm
  have h := List.all_eq_true.mp hb i (List.mem_finRange i)
  simpa only [hi, Bool.false_or, beq_iff_eq] using h

/-- Routing a pair of colors leaves all the other wires unchanged. -/
theorem pair_routes_fixes {C : Type*} (group : Fin 3) {input output : Fin 24 → C}
    (h : Routes ((pairStages group).map colorOption) input output)
    {i : Fin 24} (hi : inGroup group i = false) : output i = input i := by
  have route : ∀ (ss : List OneTurnStage) (q : Fin 24 → C),
      (∀ t ∈ ss, t ∈ pairStages group) →
      Routes (ss.map colorOption) q output → output i = q i := by
    intro ss
    induction ss with
    | nil =>
      intro q _ hq
      change q = output at hq
      rw [hq]
    | cons stage ss ih =>
      intro q hss hq
      obtain ⟨b, hb⟩ := hq
      have hr := ih (colorOption stage b q) (fun t ht => hss t (List.mem_cons_of_mem _ ht)) hb
      have hf := pair_stage_fixes group (hss stage List.mem_cons_self) b hi
      have hinv : (stage.wirePerm b).symm i = i := (stage.wirePerm b).symm_apply_eq.mpr hf.symm
      simpa only [colorOption_action, Function.comp_apply, hinv] using hr
  exact route _ input (fun _ ht => ht) h

end Rubik.Cube.Slotnet59
