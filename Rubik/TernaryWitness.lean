module

public import Rubik.NetworkBitmap
import Mathlib.Tactic

/-! Check recorded stage choices for ternary colorings. -/

@[expose] public section

namespace Rubik.Network

def rowWithout (row excluded : Nat) : Nat := row &&& (row ^^^ excluded)

private theorem rowWithout_testBit (row excluded i : Nat) :
    (rowWithout row excluded).testBit i = (row.testBit i && !excluded.testBit i) := by
  simp only [rowWithout, Nat.testBit_and, Nat.testBit_xor]
  cases row.testBit i <;> cases excluded.testBit i <;> rfl

def compatibleRow {n : Nat} (x : BitVec n) (weight : Nat) : Nat :=
  (List.finRange n).foldl
    (fun row i => if x.getLsbD i.val then rowWithout row (wireBitmap n i.val) else row)
    (weightBitmap n weight)

private theorem filterRow_spec {n : Nat} (x y : BitVec n) (wires : List (Fin n)) (row : Nat) :
    (wires.foldl
      (fun row i => if x.getLsbD i.val then rowWithout row (wireBitmap n i.val) else row)
      row).testBit y.toNat = true ↔
      row.testBit y.toNat = true ∧ ∀ i ∈ wires, x.getLsbD i.val = true → y.getLsbD i.val = false := by
  induction wires generalizing row with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons, ih]
    cases hx : x.getLsbD i.val
    · simp only [hx, Bool.false_eq_true, ite_false, List.forall_mem_cons, false_implies, true_and]
    · simp only [hx, ite_true, rowWithout_testBit, wireBitmap_testBit i.isLt,
        decide_eq_true y.isLt, Bool.true_and, Bool.and_eq_true, List.forall_mem_cons]
      rw [show y.toNat.testBit i.val = y.getLsbD i.val by rfl]
      cases y.getLsbD i.val <;> simp only [Bool.not_false, Bool.not_true,
        Bool.false_eq_true] <;> tauto

private theorem zeroBit {n : Nat} (i : Nat) : (0 : BitVec n).getLsbD i = false := by
  simp [BitVec.getLsbD]

private theorem compatibleRow_spec {n : Nat} (x y : BitVec n) (weight : Nat) :
    (compatibleRow x weight).testBit y.toNat = true ↔
      y.cpop.toNat = weight ∧ x &&& y = 0 := by
  rw [compatibleRow, filterRow_spec, weightBitmap_testBit, decide_eq_true_eq]
  simp only [List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hxi : x.getLsbD i
    · simp only [BitVec.getLsbD_and, hxi, Bool.false_and, zeroBit]
    · simpa only [BitVec.getLsbD_and, hxi, Bool.true_and, zeroBit]
        using h ⟨i, hi⟩ hxi
  · rintro ⟨hy, h⟩
    refine ⟨hy, ?_⟩
    intro i hx
    have hbit := congrArg (fun v : BitVec n => v.getLsbD i.val) h
    simpa only [BitVec.getLsbD_and, hx, Bool.true_and, zeroBit] using hbit

/-- The low bits of a selection say which stages to use, in execution order. -/
def selectStages {P : Type*} : List P → Nat → List P
  | [], _ => []
  | stage :: rest, choices =>
    let tail := selectStages rest (choices >>> 1)
    if choices.testBit 0 then stage :: tail else tail

theorem selectStages_sublist {P : Type*} (stages : List P) (choices : Nat) :
    (selectStages stages choices).Sublist stages := by
  induction stages generalizing choices with
  | nil => exact List.Sublist.slnil
  | cons stage stages ih =>
    unfold selectStages
    split
    · exact (ih _).cons_cons stage
    · exact (ih _).cons stage

def keysBitmap {n : Nat} (keys : List (BitVec n)) : Nat :=
  keys.foldr (fun key bits => (1 <<< key.toNat) ||| bits) 0

theorem keysBitmap_testBit {n : Nat} (keys : List (BitVec n)) (x : BitVec n) :
    (keysBitmap keys).testBit x.toNat = true ↔ x ∈ keys := by
  induction keys with
  | nil => simp [keysBitmap]
  | cons key keys ih =>
    have h : key.toNat = x.toNat ↔ x = key :=
      ⟨fun he => (BitVec.eq_of_toNat_eq he).symm, fun he => congrArg BitVec.toNat he.symm⟩
    change ((1 <<< key.toNat) ||| keysBitmap keys).testBit x.toNat = true ↔ x ∈ key :: keys
    simp only [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, h, ih]

/-- An entry stores the second mask in its low bits, followed by the stage choices. -/
def unpackTernaryRow (n stageCount count : Nat) (data : Nat) : List (BitVec n × Nat) :=
  (List.range count).map fun i =>
    let entry := data >>> ((n + stageCount) * i)
    (BitVec.ofNat n entry, (entry >>> n) % (1 <<< stageCount))

/-- Apply a stage directly to its two packed occupancy masks. -/
def replayStage {n : Nat} (stage : List (Fin n × Fin n)) (x : BitVec n) : BitVec n :=
  stage.foldl (fun bits pair => swapBits pair.1 pair.2 bits) x

private theorem replayStage_eq {n : Nat} (stage : List (Fin n × Fin n)) (x : BitVec n) :
    replayStage stage x = eval bitSwap stage x := by
  induction stage generalizing x with
  | nil => rfl
  | cons pair rest ih =>
    simp only [replayStage, List.foldl_cons, eval_cons, Equiv.Perm.mul_apply]
    exact ih (swapBits pair.1 pair.2 x)

/-- Replay the recorded stage choices using bit operations on the masks. -/
def replayChoices {n : Nat} :
    List (List (Fin n × Fin n)) → Nat → BitVec n × BitVec n → BitVec n × BitVec n
  | [], _, x => x
  | stage :: rest, choices, x =>
    let next := if choices.testBit 0 then (replayStage stage x.1, replayStage stage x.2) else x
    replayChoices rest (choices >>> 1) next

private theorem replayChoices_eq {n : Nat} (stages : List (List (Fin n × Fin n)))
    (choices : Nat) (x : BitVec n × BitVec n) :
    replayChoices stages choices x = eval id (selectStages (pairNetwork stages) choices) x := by
  induction stages generalizing choices x with
  | nil => rfl
  | cons stage rest ih =>
    change replayChoices (stage :: rest) choices x =
      eval id (selectStages ((eval bitSwap stage).prodCongr (eval bitSwap stage) :: pairNetwork rest) choices) x
    by_cases h : choices.testBit 0 = true
    · simp only [replayChoices, selectStages, h, ite_true, eval_cons, Equiv.Perm.mul_apply,
        id_eq, replayStage_eq]
      exact ih _ _
    · simp only [replayChoices, selectStages, h]
      exact ih _ _

def verifyTernaryRow {n : Nat} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n × BitVec n) (second count : Nat) (row : Nat × Nat) : Bool :=
  let first := BitVec.ofNat n row.1
  let entries := unpackTernaryRow n stages.length count row.2
  (keysBitmap (entries.map Prod.fst) == compatibleRow first second) &&
    entries.all (fun (y, choices) =>
      replayChoices stages choices (first, y) == target)

theorem verifyTernaryRow_correct {n : Nat} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n × BitVec n) (second count : Nat) (row : Nat × Nat)
    (h : verifyTernaryRow stages target second count row = true)
    (y : BitVec n) (hy : y.cpop.toNat = second)
    (hxy : BitVec.ofNat n row.1 &&& y = 0) :
    CanSolve (pairNetwork stages) target (BitVec.ofNat n row.1, y) := by
  let entries := unpackTernaryRow n stages.length count row.2
  simp only [verifyTernaryRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hm : y ∈ entries.map Prod.fst := by
    apply (keysBitmap_testBit _ y).mp
    change (keysBitmap ((unpackTernaryRow n stages.length count row.2).map Prod.fst)).testBit y.toNat =
      true
    rw [h.1]
    exact (compatibleRow_spec _ _ _).mpr ⟨hy, hxy⟩
  obtain ⟨⟨_, choices⟩, hentry, rfl⟩ := List.mem_map.mp hm
  refine ⟨selectStages (pairNetwork stages) choices, selectStages_sublist _ _, ?_⟩
  rw [← replayChoices_eq]
  exact h.2 _ hentry

/-- Each valid pair has a verified sublist in the record for its first mask. -/
theorem ternaryWitnesses_correct {n : Nat} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n × BitVec n) (first second count : Nat) (rows : List (Nat × Nat))
    (hfirst : keysBitmap (rows.map (fun row => BitVec.ofNat n row.1)) = weightBitmap n first)
    (hrows : ∀ row ∈ rows, verifyTernaryRow stages target second count row = true)
    (x y : BitVec n) (hx : x.cpop.toNat = first) (hy : y.cpop.toNat = second)
    (hxy : x &&& y = 0) :
    CanSolve (pairNetwork stages) target (x, y) := by
  have hm : x ∈ rows.map (fun row => BitVec.ofNat n row.1) := by
    apply (keysBitmap_testBit _ x).mp
    rw [hfirst, weightBitmap_testBit, decide_eq_true_eq]
    exact hx
  obtain ⟨row, hr, hkey⟩ := List.mem_map.mp hm
  subst x
  exact verifyTernaryRow_correct _ _ _ _ _ (hrows row hr) y hy hxy



private theorem all_chunks_of_mem {α : Type*} {count : Nat} (chunks : Vector (List α) count)
    (check : α → Bool) (h : ∀ j : Fin count, chunks[j].all check = true)
    (row : α) (hr : row ∈ chunks.toList.flatten) : check row = true := by
  obtain ⟨batch, hb, hm⟩ := List.mem_flatten.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < count := by simpa using hi
  have hall := h (⟨i, hi'⟩ : Fin count)
  change (chunks[i]'hi').all check = true at hall
  rw [← Vector.getElem_toList] at hall
  · exact List.all_eq_true.mp hall row hm
  · exact hi


/-- Check a recorded cover in small batches, then use it for every valid input. -/
theorem ternaryWitnessGroups_correct {n groupCount : Nat} (stages : List (List (Fin n × Fin n)))
    (target : BitVec n × BitVec n) (first second count : Nat)
    (groups : Vector (List (Nat × Nat)) groupCount)
    (hfirst : keysBitmap (groups.toList.flatten.map (fun row => BitVec.ofNat n row.1)) =
      weightBitmap n first)
    (hgroups : ∀ i : Fin groupCount, (groups[i].all (verifyTernaryRow stages target second count)) = true)
    (x y : BitVec n) (hx : x.cpop.toNat = first) (hy : y.cpop.toNat = second)
    (hxy : x &&& y = 0) :
    CanSolve (pairNetwork stages) target (x, y) :=
  ternaryWitnesses_correct stages target first second count groups.toList.flatten hfirst
    (all_chunks_of_mem groups (verifyTernaryRow stages target second count) hgroups) x y hx hy hxy

end Rubik.Network
