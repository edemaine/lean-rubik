module

public import Rubik.OddHTMKernelShallow
import Mathlib.Tactic

/-! Verify the saved representatives and alternate entries of short cosets. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

open WordCertificate

structure ShortCosetCertificate (shiftCount : Nat) where
  baseLength : Nat
  baseCode : Nat
  signature : Nat
  alternate : Option (Nat × Nat × Fin shiftCount)

def ShortCosetCertificate.base {n : Nat} (job : ShortCosetCertificate n) : List (Fin 18) :=
  decodeWord job.baseLength job.baseCode

def ShortCosetCertificate.check {n : Nat} (shifts : Fin n → DensePhaseTwo) (job : ShortCosetCertificate n) : Bool :=
  (wordPhaseSignature job.base == job.signature) &&
    match job.alternate with
    | none => decide (job.baseLength ≤ 2)
    | some (len, code, i) => decide (job.baseLength ≤ 3) &&
        checkCosetPoint 3 job.baseLength job.baseCode len code (shifts i)

theorem ShortCosetCertificate.signature_correct {n : Nat} {shifts : Fin n → DensePhaseTwo}
    {job : ShortCosetCertificate n} (ok : job.check shifts = true) :
    wordPhaseSignature job.base = job.signature := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1

theorem ShortCosetCertificate.solvedBy {n : Nat} {shifts : Fin n → DensePhaseTwo}
    (phaseBound : ∀ p : preservedPhase, SolvedBy 18 p.val) (ball : Phase17BallSound)
    (disjoint : ∀ i, checkShiftClearsPairs (shifts i).1 (shifts i).2.1 = true)
    {job : ShortCosetCertificate n} (ok : job.check shifts = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup) (phase : phaseOne g = phaseOne (eval action (job.base.map turnAt))) :
    SolvedBy 20 g := by
  have cert := (Bool.and_eq_true_iff.mp ok).2
  cases h : job.alternate with
  | none =>
    have length : job.baseLength ≤ 2 := by simpa only [h, decide_eq_true_eq] using cert
    apply solvedBy_twenty_of_short_base phaseBound _ reachable phase
    simpa only [ShortCosetCertificate.base, List.length_map, decodeWord_length] using length
  | some data =>
    obtain ⟨len, code, i⟩ := data
    have hcert : (decide (job.baseLength ≤ 3) &&
        checkCosetPoint 3 job.baseLength job.baseCode len code (shifts i)) = true := by
      simpa only [h] using cert
    obtain ⟨length, checked⟩ := Bool.and_eq_true_iff.mp hcert
    exact solvedBy_twenty_of_packed_entry_pair ball (of_decide_eq_true length) checked (disjoint i) reachable phase

/-- A saved index points to a representative with the same phase-one signature. -/
def checkShortRosterWord {n : Nat} (jobs : Array (ShortCosetCertificate n)) (w : List (Fin 18)) (i : Nat) : Bool :=
  jobs[i]?.any fun job => wordPhaseSignature w == job.signature

theorem solvedBy_of_checked_short_roster_word {n : Nat} {shifts : Fin n → DensePhaseTwo}
    (phaseBound : ∀ p : preservedPhase, SolvedBy 18 p.val) (ball : Phase17BallSound)
    (disjoint : ∀ j, checkShiftClearsPairs (shifts j).1 (shifts j).2.1 = true)
    {jobs : Array (ShortCosetCertificate n)} (sound : ∀ job ∈ jobs, job.check shifts = true)
    {w : List (Fin 18)} {i : Nat} (check : checkShortRosterWord jobs w i = true)
    {g : PositionPerm} (reachable : g ∈ cubeGroup) (phase : phaseOne g = phaseOne (eval action (w.map turnAt))) :
    SolvedBy 20 g := by
  cases hd : jobs[i]? with
  | none => simp [checkShortRosterWord, hd] at check
  | some job =>
    have hlt : i < jobs.size := by
      by_contra! h
      simp only [Array.getElem?_eq_none h] at hd
      cases hd
    have hj : job ∈ jobs := by
      rw [Array.getElem?_eq_getElem hlt] at hd
      exact Option.some.inj hd ▸ Array.getElem_mem (i := i) hlt
    have ok := sound job hj
    have h : wordPhaseSignature w = wordPhaseSignature job.base := by
      have sig : (wordPhaseSignature w == job.signature) = true := by
        simpa only [checkShortRosterWord, hd, Option.any_some] using check
      exact (beq_iff_eq.mp sig).trans (ShortCosetCertificate.signature_correct ok).symm
    exact job.solvedBy phaseBound ball disjoint ok reachable (phase.trans (phaseOne_eq_of_wordPhaseSignature_eq h))

/-- A compact index for all words of a fixed length, including nonminimal entries. -/
def shortWordAddress : List (Fin 18) → Nat
  | [] => 0
  | t :: ts => t.val + 18 * shortWordAddress ts

def shortWordAt : Nat → Nat → List (Fin 18)
  | 0, _ => []
  | length + 1, code => Fin.ofNat 18 code :: shortWordAt length (code / 18)

theorem shortWordAddress_lt (w : List (Fin 18)) : shortWordAddress w < 18 ^ w.length := by
  induction w with
  | nil => decide
  | cons t ts ih =>
    have h := Nat.mul_le_mul_left 18 (Nat.succ_le_of_lt ih)
    simp only [shortWordAddress, List.length_cons, pow_succ']
    have := t.isLt
    omega

theorem shortWordAt_address (w : List (Fin 18)) : shortWordAt w.length (shortWordAddress w) = w := by
  induction w with
  | nil => rfl
  | cons t ts ih =>
    simp only [shortWordAddress, shortWordAt, List.length_cons, List.cons.injEq]
    constructor
    · apply Fin.ext
      change (t.val + 18 * shortWordAddress ts) % 18 = t.val
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
    · rw [Nat.add_mul_div_left _ _ (by decide : 0 < 18), Nat.div_eq_of_lt t.isLt, Nat.zero_add, ih]

private theorem turnWord_codes (w : List Turn) : ∃ codes : List (Fin 18), codes.map turnAt = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mem_turns t)
    obtain ⟨codes, rfl⟩ := ih
    exact ⟨⟨i, turnCount ▸ hi⟩ :: codes, congrArg (· :: codes.map turnAt) he⟩

/-- Checking an index for each word of length at most three covers every coset with such an entry. -/
theorem solvedBy_of_short_roster {n : Nat} {shifts : Fin n → DensePhaseTwo}
    (phaseBound : ∀ p : preservedPhase, SolvedBy 18 p.val) (ball : Phase17BallSound)
    (disjoint : ∀ j, checkShiftClearsPairs (shifts j).1 (shifts j).2.1 = true)
    {jobs : Array (ShortCosetCertificate n)} (sound : ∀ job ∈ jobs, job.check shifts = true)
    (complete : ∀ (length : Fin 4) (code : Fin (18 ^ length.val)), ∃ i,
      checkShortRosterWord jobs (shortWordAt length.val code.val) i = true)
    (w entry : List Turn) (length : entry.length ≤ 3)
    (enters : eval action entry * eval action w ∈ phaseStabilizer) : SolvedBy 20 (eval action w) := by
  obtain ⟨codes, hs⟩ := turnWord_codes (undo inverseTurn entry)
  have hl : codes.length ≤ 3 := by rwa [← undo_length inverseTurn entry, ← hs, List.length_map] at length
  obtain ⟨i, hi⟩ := complete ⟨codes.length, by omega⟩ ⟨shortWordAddress codes, shortWordAddress_lt codes⟩
  change checkShortRosterWord jobs (shortWordAt codes.length (shortWordAddress codes)) i = true at hi
  rw [shortWordAt_address] at hi
  apply solvedBy_of_checked_short_roster_word phaseBound ball disjoint sound hi (word_mem_cubeGroup w)
  apply phaseOne_eq_iff.mpr
  rw [hs, eval_undo action inverseTurn inverseTurn_action, inv_inv]
  exact enters

end Rubik.Cube.Odd.HTM
