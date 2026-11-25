module

public import Rubik.OddHTMKernelDirectCornerRoute
import Mathlib.Tactic

/-! Reuse the corner permutations of certified coset entries across their row checks. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open PairedPhaseTwo

/-- Read one image directly from the factorial rank. -/
def unrankImageAt : (n : Nat) → Nat → Fin n → Nat
  | 0, _, i => Fin.elim0 i
  | n + 1, rank, i =>
    let head := rank / rankFactorial n
    Fin.cases head (fun j =>
      let image := unrankImageAt n (rank % rankFactorial n) j + 1
      if image == head then 0 else image) i

theorem unrankImageAt_eq (n rank : Nat) (i : Fin n) :
    unrankImageAt n rank i = (unrankImages n rank)[i.val] := by
  induction n generalizing rank with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [unrankImageAt, unrankImages, Vector.getElem_ofFn, Fin.eta]
    refine Fin.cases rfl (fun j => ?_) i
    simp only [Fin.cases_succ, ih]

def checkRecordedOrbitCorner (axis : Fin 16) (invert : Bool) (source target : Fin 40320) : Bool :=
  (List.finRange 8).all fun i =>
    let j := axialImage axis false i
    let k := axialImage axis false (Fin.ofNat 8 (unrankImageAt 8 target.val i))
    if invert then unrankImageAt 8 source.val k == j.val
    else unrankImageAt 8 source.val j == k.val

theorem checkRecordedOrbitCorner_eq (axis : Fin 16) (invert : Bool) (source target : Fin 40320) :
    checkRecordedOrbitCorner axis invert source target = checkOrbitCorner axis invert source target := by
  simp only [checkRecordedOrbitCorner, checkOrbitCorner, unrankImageAt_eq]

/-- Check a corner translation using the recorded images of the entry's adjustment. -/
def checkRecordedCornerTranslation (adjustment : Vector (Fin 8) 8) (source target : Fin 40320) : Bool :=
  (List.finRange 8).all fun i =>
    adjustment[(Fin.ofNat 8 (unrankImageAt 8 source.val i)).val] == Fin.ofNat 8 (unrankImageAt 8 target.val i)

theorem recordedCornerTranslation_eq {shift : List (Fin 10)} {adjustment : Vector (Fin 8) 8}
    {source target : Fin 40320}
    (correct : ∀ i : Fin 8, adjustment[i.val] = corners (routedPhaseWord shift) i)
    (checked : checkRecordedCornerTranslation adjustment source target = true) :
    routedCornerImage shift source = target := by
  rw [routedCornerImage_correct]
  change (permIndex 8) (corners (routedPhaseWord shift) * (permIndex 8).symm source) = target
  have images : corners (routedPhaseWord shift) * (permIndex 8).symm source = (permIndex 8).symm target := by
    apply Equiv.ext
    intro i
    have h := List.all_eq_true.mp checked i (List.mem_finRange i)
    simp only [unrankImageAt_eq, unrankImages_correct 8 source, unrankImages_correct 8 target, Vector.getElem_ofFn,
      Fin.eta, Fin.ofNat_val_eq_self] at h
    rw [correct _] at h
    exact beq_iff_eq.mp h
  rw [images]
  exact (permIndex 8).apply_symm_apply target

def CosetRowSource.checkRecorded {n m : Nat}
    (entries : Fin n → CosetEntryWord) (images : Fin n → Vector (Fin 8) 8)
    (seeds : Fin m → Nat × Fin 40320) (budget : Nat) (corner : Fin 40320)
    (w : CosetRowSource n m) : Bool :=
  checkRecordedCornerTranslation (images w.entry) corner w.corner &&
    checkRecordedOrbitCorner w.symmetry w.inverse w.corner w.representative &&
    (pullCornerPath w.path w.representative == (seeds w.seed).2) &&
    decide ((entries w.entry).moves.length + ((seeds w.seed).1 + w.path.length) ≤ budget)

theorem CosetRowSource.sound_recorded {n m budget : Nat} {base : List (Fin 18)} {corner : Fin 40320}
    {entries : Fin n → CosetEntryWord} {images : Fin n → Vector (Fin 8) 8}
    {seeds : Fin m → Nat × Fin 40320} {w : CosetRowSource n m}
    (entry : (entries w.entry).check base = true)
    (image : ∀ i : Fin 8, (images w.entry)[i.val] = corners (routedPhaseWord (entries w.entry).shift) i)
    (seed : RowSound (seeds w.seed).1 (seeds w.seed).2 physicalBits)
    (checked : w.checkRecorded entries images seeds budget corner = true) :
    CosetRowSound (eval action (base.map WordCertificate.turnAt)) budget corner physicalBits := by
  simp only [CosetRowSource.checkRecorded, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨translation, orbit⟩, route⟩, fit⟩ := checked
  rw [checkRecordedOrbitCorner_eq] at orbit
  exact CosetRowSound.of_corner_path (CosetEntryWord.hit entry)
    (recordedCornerTranslation_eq image translation) orbit (beq_iff_eq.mp route) (of_decide_eq_true fit) seed

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
