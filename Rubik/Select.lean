module

public import Rubik.NetworkCompose

/-! Executable subsequence selection on one orbit. -/

@[expose] public section

namespace Rubik.Network

variable {S : Type*}

/-- Execute a mask using the same stage order as `CanSolve`. -/
def runMask : List (Equiv.Perm S) → List Bool → S → S
  | [], _, q => q
  | p :: ps, bits, q =>
    runMask ps (bits.drop 1) (if bits.headD false then p q else q)

/-- Search the skip branch before the take branch. The cost records a unit
for each call, including each comparison at a leaf. -/
def findMask [DecidableEq S] (target : S) :
    List (Equiv.Perm S) → S → Option (List Bool) × ℕ
  | [], q => (if q = target then some [] else none, 1)
  | p :: ps, q =>
    let skip := findMask target ps q
    match skip.1 with
    | some bits => (some (false :: bits), skip.2 + 1)
    | none =>
      let take := findMask target ps (p q)
      (take.1.map (true :: ·), skip.2 + take.2 + 1)

theorem findMask_cost [DecidableEq S] (target : S) (stages : List (Equiv.Perm S)) (q : S) :
    (findMask target stages q).2 + 1 ≤ 2 ^ (stages.length + 1) := by
  induction stages generalizing q with
  | nil => simp [findMask]
  | cons p ps ih =>
    cases hs : (findMask target ps q).1 <;>
      simp only [findMask, hs, List.length_cons, pow_succ]
    all_goals have hskip := ih q
    all_goals have htake := ih (p q)
    all_goals omega

theorem findMask_sound [DecidableEq S] {target q : S}
    {stages : List (Equiv.Perm S)} {bits : List Bool}
    (h : (findMask target stages q).1 = some bits) :
    bits.length = stages.length ∧ runMask stages bits q = target := by
  induction stages generalizing q bits with
  | nil =>
    by_cases hq : q = target
    · simp only [findMask, hq, ite_true, Option.some.injEq] at h
      subst bits
      exact ⟨rfl, hq⟩
    · simp [findMask, hq] at h
  | cons p ps ih =>
    cases hs : (findMask target ps q).1 with
    | some skip =>
      simp only [findMask, hs, Option.some.injEq] at h
      subst bits
      obtain ⟨hlen, hrun⟩ := ih hs
      exact ⟨by simp [hlen], hrun⟩
    | none =>
      cases ht : (findMask target ps (p q)).1 with
      | none => simp [findMask, hs, ht] at h
      | some take =>
        simp only [findMask, hs, ht, Option.map_some, Option.some.injEq] at h
        subst bits
        obtain ⟨hlen, hrun⟩ := ih ht
        exact ⟨by simp [hlen], hrun⟩

theorem findMask_complete [DecidableEq S] (target : S) (stages : List (Equiv.Perm S)) (q : S)
    (h : CanSolve stages target q) :
    ∃ bits, (findMask target stages q).1 = some bits := by
  obtain ⟨steps, hsteps, hsolves⟩ := h
  induction hsteps generalizing q with
  | slnil =>
    exact ⟨[], by simp [findMask, show q = target from hsolves]⟩
  | cons p _ ih =>
    obtain ⟨bits, hb⟩ := ih q hsolves
    exact ⟨false :: bits, by simp [findMask, hb]⟩
  | @cons_cons us vs p _ ih =>
    cases hs : (findMask target vs q).1 with
    | some skip => exact ⟨false :: skip, by simp [findMask, hs]⟩
    | none =>
      have ht : eval id us (p q) = target := by
        simpa only [eval_cons, Equiv.Perm.mul_apply, id_eq] using hsolves
      obtain ⟨take, hb⟩ := ih (p q) ht
      exact ⟨true :: take, by simp [findMask, hs, hb]⟩


theorem runMask_append {S : Type*} (left right : List (Equiv.Perm S))
    (before after : List Bool) (h : before.length = left.length) (q : S) :
    runMask (left ++ right) (before ++ after) q = runMask right after (runMask left before q) := by
  induction left generalizing q before with
  | nil =>
    have hb : before = [] := List.length_eq_zero_iff.mp h
    subst before
    rfl
  | cons p ps ih =>
    cases before with
    | nil => simp at h
    | cons bit rest =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases bit <;> exact ih rest h _

theorem runMask_sublist {S : Type*} (stages : List (Equiv.Perm S)) (bits : List Bool) (q : S) :
    CanSolve stages (runMask stages bits q) q := by
  induction stages generalizing q bits with
  | nil => exact ⟨[], .slnil, rfl⟩
  | cons p ps ih =>
    cases hb : bits.headD false
    · obtain ⟨steps, hs, hr⟩ := ih (bits.drop 1) q
      refine ⟨steps, hs.cons p, ?_⟩
      change eval id steps q =
        runMask ps (bits.drop 1) (if bits.headD false then p q else q)
      rw [hb]
      exact hr
    · obtain ⟨steps, hs, hr⟩ := ih (bits.drop 1) (p q)
      refine ⟨p :: steps, hs.cons_cons p, ?_⟩
      rw [eval_cons, Equiv.Perm.mul_apply]
      change eval id steps (p q) =
        runMask ps (bits.drop 1) (if bits.headD false then p q else q)
      rw [hb]
      exact hr

theorem pack_runMask {n : ℕ} {C : Type*} (flag : C → Bool)
    (stages : List (List (Fin n × Fin n))) (bits : List Bool) (q : Fin n → C) :
    pack (flag ∘ runMask (colorNetwork stages) bits q) =
      runMask (bitNetwork stages) bits (pack (flag ∘ q)) := by
  induction stages generalizing bits q with
  | nil => rfl
  | cons s ss ih =>
    change pack (flag ∘ runMask (colorNetwork ss) (bits.drop 1)
        (if bits.headD false then eval colorSwap s q else q)) =
      runMask (bitNetwork ss) (bits.drop 1)
        (if bits.headD false then eval bitSwap s (pack (flag ∘ q)) else pack (flag ∘ q))
    rw [ih]
    split <;> simp_all only [packing_commutes]

/-- Keep the covered inputs for each suffix of a selective network. -/
def coverageLayers {S : Type*} [BEq S] [Hashable S] :
    List (Equiv.Perm S) → S → List (Std.HashSet S)
  | [], target => [(∅ : Std.HashSet S).insert target]
  | p :: ps, target =>
    let layers := coverageLayers ps target
    let tail := layers.headD ∅
    tail.insertMany (tail.toList.map p.symm) :: layers

theorem coverageLayers_head {S : Type*} [BEq S] [LawfulBEq S] [Hashable S]
    (stages : List (Equiv.Perm S)) (target : S) :
    (coverageLayers stages target).headD ∅ = coverage stages target := by
  induction stages with
  | nil => rfl
  | cons p ps ih => simp only [coverageLayers, List.headD_cons, ih, coverage]

/-- Follow the backward coverage sets, skipping a stage whenever the
remaining stages already cover the current state. -/
def maskFromLayers {S : Type*} [BEq S] [Hashable S] :
    List (Equiv.Perm S) → List (Std.HashSet S) → S → List Bool
  | [], _, _ => []
  | p :: ps, layers, q =>
    let tail := layers.drop 1
    let take := !(tail.headD ∅).contains q
    take :: maskFromLayers ps tail (if take then p q else q)

theorem maskFromLayers_spec {S : Type*} [BEq S] [LawfulBEq S] [Hashable S]
    (stages : List (Equiv.Perm S)) (target q : S) (hq : q ∈ coverage stages target) :
    let bits := maskFromLayers stages (coverageLayers stages target) q
    bits.length = stages.length ∧ runMask stages bits q = target := by
  induction stages generalizing q with
  | nil =>
    have he : target = q := by simpa [coverage] using hq
    exact ⟨rfl, he.symm⟩
  | cons p ps ih =>
    have hor : q ∈ coverage ps target ∨ p q ∈ coverage ps target := by
      simp only [coverage, Std.HashSet.mem_insertMany_list, List.contains_iff_mem,
        List.mem_map, Std.HashSet.mem_toList, Equiv.symm_apply_eq] at hq
      rcases hq with h | ⟨y, hy, rfl⟩
      · exact Or.inl h
      · exact Or.inr hy
    let layers := coverageLayers ps target
    have htest : (layers.headD ∅).contains q = (coverage ps target).contains q :=
      congrArg (fun (s : Std.HashSet S) => s.contains q) (coverageLayers_head ps target)
    by_cases hq' : q ∈ coverage ps target
    · have hb : ((coverageLayers ps target).headD ∅).contains q = true :=
        htest.trans (Std.HashSet.contains_iff_mem.mpr hq')
      obtain ⟨hlen, hrun⟩ := ih q hq'
      simp only [coverageLayers, maskFromLayers, List.drop_succ_cons, List.drop_zero]
      simp only [hb, Bool.not_true, Bool.false_eq_true, ite_false, List.length_cons, hlen,
        runMask, List.drop_succ_cons, List.drop_zero, List.headD_cons, hrun, and_self]
    · have hb : ((coverageLayers ps target).headD ∅).contains q = false := htest.trans
        (Bool.eq_false_iff.mpr fun h => hq' (Std.HashSet.contains_iff_mem.mp h))
      obtain ⟨hlen, hrun⟩ := ih (p q) (hor.resolve_left hq')
      simp only [coverageLayers, maskFromLayers, List.drop_succ_cons, List.drop_zero]
      simp only [hb, Bool.not_false, ite_true, List.length_cons, hlen, runMask,
        List.drop_succ_cons, List.drop_zero, List.headD_cons, hrun, and_self]

/-- Use a binary projection to route one splitter. The coverage table can be
shared by each orbit routed through the same stage list. -/
def binaryMask {n : ℕ} {C : Type*} (flag : C → Bool)
    (stages : List (List (Fin n × Fin n))) (target : BitVec n) : (Fin n → C) → List Bool :=
  let network := bitNetwork stages
  let layers := coverageLayers network target
  fun q => maskFromLayers network layers (pack (flag ∘ q))

theorem binaryMask_spec {n : ℕ} {C : Type*} (flag : C → Bool)
    (stages : List (List (Fin n × Fin n))) (target : BitVec n) (q : Fin n → C)
    (h : CanSolve (bitNetwork stages) target (pack (flag ∘ q))) :
    (binaryMask flag stages target q).length = stages.length ∧
    ∀ i : Fin n, flag (runMask (colorNetwork stages) (binaryMask flag stages target q) q i) =
      target.getLsbD i.val := by
  obtain ⟨hlen, hrun⟩ := maskFromLayers_spec _ _ _ ((mem_coverage _ _ _).mpr h)
  refine ⟨?_, fun i => ?_⟩
  · simpa only [binaryMask, bitNetwork, List.length_map] using hlen
  have hh := pack_runMask flag stages (binaryMask flag stages target q) q
  change runMask (bitNetwork stages) (binaryMask flag stages target q) (pack (flag ∘ q)) = target at hrun
  rw [hrun] at hh
  have heq := congrArg (fun (x : BitVec n) => x.getLsbD i.val) hh
  rwa [getLsbD_pack] at heq

end Rubik.Network
