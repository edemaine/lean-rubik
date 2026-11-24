module

public import Rubik.OddHTMBitmap
public import Rubik.OddHTMPhaseTwo
public import Rubik.OddHTMSymmetry
import Mathlib.Tactic

/-! Stream canonical search hits, run bitmap prepasses, and check
the remaining witnesses for one coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

/-- Visit one hit at a time, without materializing the search tree or its leaves. -/
def foldSearch {A : Type} (estimate : PhaseKey → ℕ) (emit : A → PositionPerm → A) :
    ℕ → Option Turn → PositionPerm → A → A
  | 0, _, p, acc => if phaseOne p = phaseOne 1 then emit acc p else acc
  | n + 1, previous, p, acc =>
    if estimate (phaseOne p) ≤ n + 1 then
      (turns.filter fun t => previous.all fun prev => decide (Next prev t)).foldl
        (fun acc t => foldSearch estimate emit n (some t) (action t * p) acc) acc
    else acc

theorem foldSearch_eq {A : Type} (estimate : PhaseKey → ℕ) (emit : A → PositionPerm → A)
    (n : ℕ) (previous : Option Turn) (p : PositionPerm) (acc : A) :
    foldSearch estimate emit n previous p acc = (search estimate n previous p).foldl emit acc := by
  induction n generalizing previous p acc with
  | zero =>
    by_cases h : phaseOne p = phaseOne 1
    · simp [foldSearch, search, h]
    · simp [foldSearch, search, h]
  | succ n ih =>
    by_cases h : estimate (phaseOne p) ≤ n + 1
    · simp only [foldSearch, search, h, ite_true, List.foldl_flatMap]
      congr 1
      funext acc t
      exact ih (some t) (action t * p) acc
    · simp [foldSearch, search, h]

namespace CosetBitmap

theorem Sound.mono {chain : StabilizerChain} {p : PositionPerm} {k l : ℕ}
    {bytes : ByteArray} (h : Sound chain p k bytes) (hle : k ≤ l) :
    Sound chain p l bytes := by
  intro i hi
  obtain ⟨g, hg, hs⟩ := h i hi
  exact ⟨g, hg, hs.1, solvedBy_mono hs.2 hle⟩

/-- Stream all search hits through the specified seed depth into the bitmap. -/
def seed (chain : StabilizerChain) (estimate : PhaseKey → ℕ) (p : PositionPerm) :
    ℕ → ByteArray
  | 0 => foldSearch estimate (insertHit chain) 0 none p (empty chain.order)
  | n + 1 => foldSearch estimate (insertHit chain) (n + 1) none p (seed chain estimate p n)

theorem seed_sound (chain : StabilizerChain) {estimate : PhaseKey → ℕ}
    (hadm : Admissible estimate) (p : PositionPerm) (n : ℕ) :
    Sound chain p n (seed chain estimate p n) := by
  have hfold (n : ℕ) (bytes : ByteArray) (hb : Sound chain p n bytes) :
      Sound chain p n (foldSearch estimate (insertHit chain) n none p bytes) := by
    rw [foldSearch_eq]
    apply sound_markHits hb
    intro g hg
    have he := (mem_search hadm n none p g).mp hg
    obtain ⟨hf, w, hw, hact⟩ := he
    exact cosetHit_iff.mpr ⟨hf, w, ((mem_continuations _ _ _).mp hw).1.le, hact⟩
  induction n with
  | zero => exact hfold 0 _ (empty_sound _ _ _)
  | succ n ih => exact hfold (n + 1) _ (ih.mono (Nat.le_succ n))

def prepassAt (chain : StabilizerChain) (source : ByteArray) (i : ℕ) (dest : ByteArray) : ByteArray :=
  if marked source i then
    let h := chain.unrank i
    markHits chain dest (phaseTwoMoves.map fun t => action t * h)
  else dest

theorem prepassAt_sound {chain : StabilizerChain} {p : PositionPerm} {k : ℕ}
    {source dest : ByteArray} (hs : Sound chain p k source)
    (hd : Sound chain p (k + 1) dest) (i : ℕ) :
    Sound chain p (k + 1) (prepassAt chain source i dest) := by
  unfold prepassAt
  split
  · rename_i hmark
    obtain ⟨g, hg, hh⟩ := hs i hmark
    rw [(chain.rank_sound g hg).2.2]
    apply sound_markHits hd
    intro h hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    exact cosetHit_prepass hh ht
  · exact hd

/-- One prepass reads the previous bitmap and writes only solutions that use
at most one additional move. -/
def bitmapPrepass (chain : StabilizerChain) (source : ByteArray) : ByteArray :=
  chain.order.fold (fun i _ acc => prepassAt chain source i acc) source

theorem bitmapPrepass_sound {chain : StabilizerChain} {p : PositionPerm} {k : ℕ}
    {source : ByteArray} (h : Sound chain p k source) :
    Sound chain p (k + 1) (bitmapPrepass chain source) := by
  have hp (n : ℕ) : Sound chain p (k + 1) (n.fold (fun i _ acc => prepassAt chain source i acc) source) := by
    induction n with
    | zero => simpa only [Nat.fold_zero] using h.mono (Nat.le_succ k)
    | succ n ih => rw [Nat.fold_succ]; exact prepassAt_sound h ih n
  exact hp chain.order

def prepasses (chain : StabilizerChain) (seed : ByteArray) : ℕ → ByteArray
  | 0 => seed
  | n + 1 => bitmapPrepass chain (prepasses chain seed n)

theorem prepasses_sound {chain : StabilizerChain} {p : PositionPerm} {k : ℕ}
    {source : ByteArray} (h : Sound chain p k source) (n : ℕ) :
    Sound chain p (k + n) (prepasses chain source n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact bitmapPrepass_sound ih

/-- Check the lengths and phase-one endpoints of residual search words
before using them to mark additional positions. -/
def residualHits (p : PositionPerm) (k : ℕ) (words : List (List Turn)) : List PositionPerm :=
  words.filterMap fun w =>
    let h := eval action w * p
    if w.length ≤ k ∧ phaseOne h = phaseOne 1 then some h else none

theorem residualHits_sound (p : PositionPerm) (k : ℕ) (words : List (List Turn))
    (h : PositionPerm) (hh : h ∈ residualHits p k words) : CosetHit p k h := by
  obtain ⟨w, _, he⟩ := List.mem_filterMap.mp hh
  dsimp only at he
  split at he
  · rename_i hcheck
    have hq := Option.some.inj he
    subst h
    exact cosetHit_iff.mpr ⟨phaseOne_solved_iff.mp hcheck.2, w, hcheck.1, rfl⟩
  · contradiction

end CosetBitmap

theorem word_mem_cubeGroup (w : List Turn) : eval action w ∈ cubeGroup := by
  induction w with
  | nil => rw [eval_nil]; exact one_mem _
  | cons t w ih =>
    rw [eval_cons]
    exact mul_mem ih (Subgroup.subset_closure (List.mem_map.mpr ⟨t, mem_turns t, rfl⟩))

theorem phaseTwoGroup_products (p : PositionPerm) :
    p ∈ phaseTwoGroup ↔ p ∈ phaseTwoChain.products := by
  have h : phaseTwoGroup = phaseTwoChain.generated := chainGroup_eq phaseTwoChain_verified
  have hw := phaseTwoChain_verified
  simp only [verifies, Bool.and_eq_true] at hw
  rw [h, phaseTwoChain.products_eq_generated hw.1.1.1 p]

structure CosetJob where
  representative : List Turn
  searchDepth : ℕ
  passes : ℕ
  residual : List (List Turn)

def CosetJob.position (job : CosetJob) : PositionPerm := eval action job.representative

def checkCoset (estimate : PhaseKey → ℕ) (k : ℕ) (job : CosetJob) : Bool :=
  if job.searchDepth + job.passes ≤ k then
    let p := job.position
    let seed := CosetBitmap.seed phaseTwoChain estimate p job.searchDepth
    let passes := CosetBitmap.prepasses phaseTwoChain seed job.passes
    let all := CosetBitmap.markHits phaseTwoChain passes (CosetBitmap.residualHits p k job.residual)
    CosetBitmap.full all phaseTwoChain.order
  else false

/-- A verified job provides a bounded solution for every reachable position
with the same phase-one key as its representative. -/
theorem checkCoset_sound {estimate : PhaseKey → ℕ} (hadm : Admissible estimate)
    {k : ℕ} {job : CosetJob} (hj : checkCoset estimate k job = true)
    {g : PositionPerm} (hg : g ∈ cubeGroup) (hc : phaseOne g = phaseOne job.position) :
    SolvedBy k g := by
  unfold checkCoset at hj
  split at hj
  · rename_i hbound
    let p := job.position
    have hp : p ∈ cubeGroup := word_mem_cubeGroup job.representative
    let a := g⁻¹ * p
    have hm : a ∈ phaseTwoGroup := (phaseOne_eq_iff_phaseTwo hp hg).mp hc.symm
    have hsep := phaseTwoChain_verified
    simp only [verifies, Bool.and_eq_true] at hsep
    have hseed := CosetBitmap.seed_sound phaseTwoChain hadm p job.searchDepth
    have hpass := (CosetBitmap.prepasses_sound hseed job.passes).mono hbound
    have hall := CosetBitmap.sound_markHits hpass _ (CosetBitmap.residualHits_sound p k job.residual)
    have hh := (CosetBitmap.full_coset hsep.1.1.2 hall hj a ((phaseTwoGroup_products a).mp hm)).2
    change SolvedBy k (p * a⁻¹) at hh
    rw [show p * a⁻¹ = g by dsimp [a]; group] at hh
    exact hh
  · contradiction

/-- The per-coset checks and a symmetry cover suffice for the paper's bound. -/
theorem diameter20_of_jobs {estimate : PhaseKey → ℕ} (hadm : Admissible estimate)
    (jobs : List CosetJob) (hcheck : jobs.all (checkCoset estimate 20) = true)
    (hcover : ∀ w : List Turn, ∃ s ∈ symmetries, ∃ job ∈ jobs,
      phaseOne (s⁻¹ * eval action w * s) = phaseOne job.position) :
    OuterDiameterLE 20 := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, job, hj, hc⟩ := hcover w
  have hg : s⁻¹ * eval action w * s ∈ cubeGroup := by
    -- All 48 symmetries have their inverse in the same set.
    obtain ⟨v, _, he⟩ := word_conjugate (symmetries_inv hs) w
    rw [inv_inv] at he
    rw [← he]
    exact word_mem_cubeGroup v
  have hsol := checkCoset_sound hadm (List.all_eq_true.mp hcheck job hj) hg hc
  have he := solvedBy_conjugate hs hsol
  rwa [show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at he

end Rubik.Cube.Odd.HTM
