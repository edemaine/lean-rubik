module

public import Rubik.Slotnet61SelectorOrder
public import Rubik.RAMDescriptorWriter
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Enumerate the candidate ranks for one depth. Each candidate replays the
same incidence list. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorDepth

open Cslib.WordRAM GeometryEnumeration IntegerScores
open SelectorHeaderWriter (Parameters Registers Config RegistersFor)

attribute [local irreducible] letters

abbrev bank (i : Fin 54) : Fin 58 := Fin.castAdd 4 i
abbrev sel (i : Fin 43) : Fin 58 := bank (SelectorIncidence.headerBank i)
abbrev idx : Fin 58 := 54
abbrev limit : Fin 58 := 55
abbrev incBase : Fin 58 := 56
abbrev incEnd : Fin 58 := 57

abbrev source := bank SelectorIncidence.source
abbrev stop := bank SelectorIncidence.stop
abbrev one := sel SelectorHeaderWriter.one
abbrev zero := sel SelectorHeaderWriter.zero
abbrev dest := bank SelectorIncidence.dest
abbrev candidate := sel SelectorHeaderWriter.candidate
abbrev offset := sel SelectorHeaderWriter.offset
abbrev weights := bank SelectorIncidence.weights
abbrev stride := bank SelectorIncidence.stride

def reset : Code .standard 58 := ram[
  source ← incBase;
  stop ← incEnd;
  candidate ← idx;
  offset ← zero ]

def step : Code .standard 58 :=
  .seq reset (.seq (SelectorCandidate.code.rename bank) (ram[idx ← idx + one]))

def code : Code .standard 58 := .loop (.lt idx limit) step

def stable (p : Parameters) : Parameters := SelectorCandidate.clearRows {p with candidate := 0}

def parameters (p : Parameters) (i : ℕ) : Parameters := {p with candidate := i, offset := 0}

def records {m : ℕ} (p : Parameters) (u : ℕ) (ranks : List (Fin letters)) (xs : List (Incidence m)) :=
  (List.range letters).flatMap (fun k => SelectorCandidate.records (parameters p k) u ranks xs)

theorem records_length {m : ℕ} (p : Parameters) (u : ℕ) (ranks : List (Fin letters)) (xs : List (Incidence m)) :
    (records p u ranks xs).length = letters * (xs.length * (25 * ranks.length)) := by
  unfold records
  rw [RAMDescriptorWriter.records_length (s := xs.length * (25 * ranks.length)) _ _
    (fun _ => SelectorCandidate.records_length ..), List.length_range]

private theorem same_records {m : ℕ} (p q : Parameters) (i u : ℕ) (ranks : List (Fin letters))
    (xs : List (Incidence m)) (h : stable p = stable q) :
    SelectorCandidate.records (parameters p i) u ranks xs =
      SelectorCandidate.records (parameters q i) u ranks xs := by
  have he : ∀ (v : Incidence m) (k : ℕ),
      SelectorCandidate.atIncidence (parameters p i) u v k =
        SelectorCandidate.atIncidence (parameters q i) u v k := by
    intro v k
    cases p
    cases q
    simp only [stable, SelectorCandidate.clearRows, Parameters.mk.injEq] at h
    simp_all [parameters, SelectorCandidate.atIncidence, SelectorIncidence.Parameters.withIncidence,
      SelectorRanks.update]
  unfold SelectorCandidate.records
  simp only [he]

private theorem same_params {m : ℕ} (p q : Parameters) (i u : ℕ) (v : Incidence m) (k : ℕ)
    (h : stable p = stable q) :
    SelectorCandidate.atIncidence (parameters p i) u v k =
      SelectorCandidate.atIncidence (parameters q i) u v k := by
  cases p
  cases q
  simp only [stable, SelectorCandidate.clearRows, Parameters.mk.injEq] at h
  simp_all [parameters, SelectorCandidate.atIncidence, SelectorIncidence.Parameters.withIncidence, SelectorRanks.update]

private theorem reset_exec {w b e i : ℕ} (x : Data 58) (hb : x.regs incBase = b) (he : x.regs incEnd = e)
    (hi : x.regs idx = i) (hz : x.regs zero = 0) :
    ExecWithin w reset x ((((x.set source b).set stop e).set candidate i).set offset 0) 4 := by
  ram_eval [reset, hb, he, hi, hz]

private theorem rekey {p : Parameters} {k : ℕ} {x y : Data 43} (h : Registers x p)
    (hc : y.regs SelectorHeaderWriter.candidate = k) (ho : y.regs SelectorHeaderWriter.offset = 0)
    (hf : ∀ r : Fin 43, r ≠ SelectorHeaderWriter.candidate → r ≠ SelectorHeaderWriter.offset → y.regs r = x.regs r) :
    Registers y (parameters p k) where
  c0 := (hf _ (by decide) (by decide)).trans h.c0
  c1 := (hf _ (by decide) (by decide)).trans h.c1
  c2 := (hf _ (by decide) (by decide)).trans h.c2
  c4 := (hf _ (by decide) (by decide)).trans h.c4
  c6 := (hf _ (by decide) (by decide)).trans h.c6
  c24 := (hf _ (by decide) (by decide)).trans h.c24
  cLetters := (hf _ (by decide) (by decide)).trans h.cLetters
  cOrbit := (hf _ (by decide) (by decide)).trans h.cOrbit
  cOn := (hf _ (by decide) (by decide)).trans h.cOn
  cOff := (hf _ (by decide) (by decide)).trans h.cOff
  hSide := (hf _ (by decide) (by decide)).trans h.hSide
  hRaw := (hf _ (by decide) (by decide)).trans h.hRaw
  hRoutes := (hf _ (by decide) (by decide)).trans h.hRoutes
  hDepth := (hf _ (by decide) (by decide)).trans h.hDepth
  hCandidate := hc
  hTerms := (hf _ (by decide) (by decide)).trans h.hTerms
  hOffset := ho
  hStage := (hf _ (by decide) (by decide)).trans h.hStage
  hFirst := (hf _ (by decide) (by decide)).trans h.hFirst
  hColumn := (hf _ (by decide) (by decide)).trans h.hColumn
  hRank := (hf _ (by decide) (by decide)).trans h.hRank
  hScore := (hf _ (by decide) (by decide)).trans h.hScore
  hUnset := (hf _ (by decide) (by decide)).trans h.hUnset
  hCache := (hf _ (by decide) (by decide)).trans h.hCache
  hTerm := (hf _ (by decide) (by decide)).trans h.hTerm
  hSelector := (hf _ (by decide) (by decide)).trans h.hSelector
  hRankBase := (hf _ (by decide) (by decide)).trans h.hRankBase
  hFixed := (hf _ (by decide) (by decide)).trans h.hFixed

structure Inputs {m : ℕ} (x : Data 58) (p : Parameters) (xs : List (Incidence m))
    (v : List (Fin letters)) (base rankBase weightBase : ℕ) : Prop where
  header : Registers (((x.comap bank).comap SelectorIncidence.rankBank).comap SelectorRanks.bank) p
  incFrom : x.regs incBase = base
  incTo : x.regs incEnd = base + xs.length * 4
  endCandidate : x.regs limit = letters
  weightStart : x.regs weights = weightBase
  weightStride : x.regs stride = 2 * (m + 1)
  rankStart : ((x.comap bank).comap SelectorIncidence.rankBank).regs SelectorRanks.table = rankBase
  rankLimit : ((x.comap bank).comap SelectorIncidence.rankBank).regs SelectorRanks.stop = v.length

set_option maxHeartbeats 2000000 in
/-- The selector output for one depth is linear in its incidence count,
with a constant from the fixed alphabet. -/
theorem exec {w m u base rankBase weightBase out : ℕ} (p : Parameters) (xs : List (Incidence m))
    (ranks : List (Fin letters)) (x : Data 58) (hlen : ranks.length = letters)
    (hr : Inputs x p xs ranks base rankBase weightBase) (hi : x.regs idx = 0) (ho : x.regs dest = out)
    (hm : 0 < p.m) (hGap : rankBase + ranks.length ≤ out)
    (hFit : Fits w (out + (records p u ranks xs).length)) (hRead : Fits w (base + xs.length * 4))
    (hOffset : Fits w (xs.length * letters)) (hCandidate : Fits w letters)
    (hInput : base + xs.length * 4 ≤ out ∨ out + (records p u ranks xs).length ≤ base)
    (hProtect : weightBase + 122 * (m + 1) ≤ out ∨ out + (records p u ranks xs).length ≤ weightBase)
    (hRankData : Block.HoldsList rankBase (ranks.map Fin.val) x.mem)
    (hRows : Block.HoldsList base (xs.flatMap Incidence.words) x.mem)
    (hWeightFit : Fits w (weightBase + 122 * (m + 1)))
    (hWeightData : ∀ v ∈ xs, ∀ j ≤ tableHeight m u v.1.stage,
      x.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j) = unset v.1.stage ^ j ∧
      x.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j + 1) =
        weight (11440 * u) j (substripLimit v.1.stage u))
    (hHeight : ∀ v ∈ xs, 0 < v.1.interval.height ∧ v.1.interval.height ≤ tableHeight m u v.1.stage)
    (hSpace : ∀ i < letters, ∀ (j : Fin xs.length) (k : Fin ranks.length), SelectorHeaderWriter.Space w
      (SelectorRanks.update (SelectorCandidate.atIncidence (parameters p i) u (xs.get j) j.val) k.val
        (ranks.get k).val)) :
    ∃ y q, ExecWithin w code x y (((83 * letters + 22) * xs.length + 9) * letters + 2) ∧
      Inputs y q xs ranks base rankBase weightBase ∧ stable q = stable p ∧
      y.regs dest = out + (records p u ranks xs).length ∧
      Block.HoldsList out (records p u ranks xs) y.mem ∧
      ∀ a, a < out ∨ out + (records p u ranks xs).length ≤ a → y.mem a = x.mem a := by
  let row (k : ℕ) := SelectorCandidate.records (parameters p k) u ranks xs
  let S := xs.length * (25 * ranks.length)
  let ws := records p u ranks xs
  let safe (a : ℕ) := a < out ∨ out + ws.length ≤ a
  let R (y : Data 58) :=
    (∃ q, Inputs y q xs ranks base rankBase weightBase ∧ stable q = stable p) ∧
    ∀ a, safe a → y.mem a = x.mem a
  have hlen' (k : ℕ) : (row k).length = S := SelectorCandidate.records_length ..
  have hprefix (k : ℕ) : ((List.range k).flatMap row).length = k * S := by
    rw [RAMDescriptorWriter.records_length _ _ hlen', List.length_range]
  have hWhole : ws.length = letters * S := records_length ..
  have hR : R x := ⟨⟨p, hr, rfl⟩, fun _ _ => rfl⟩
  have hStep (y : Data 58) (hy : R y) (hk : y.regs idx < letters)
      (hyD : y.regs dest = out + ((List.range (y.regs idx)).flatMap row).length) :
      let k := y.regs idx
      let start := y.regs dest
      ∃ z, ExecWithin w step y z ((83 * letters + 22) * xs.length + 7) ∧
        R z ∧ z.regs idx = k + 1 ∧ z.regs dest = start + (row k).length ∧
        Block.HoldsList start (row k) z.mem ∧
        ∀ loc, loc < start ∨ start + (row k).length ≤ loc → z.mem loc = y.mem loc := by
    let k := y.regs idx
    let b := base + xs.length * 4
    obtain ⟨⟨q, hyReg, hq⟩, hyMem⟩ := hy
    let a := (((y.set source base).set stop b).set candidate k).set offset 0
    have hyZero : y.regs zero = 0 := hyReg.header.c0
    have ha : ExecWithin w reset y a 4 := reset_exec y hyReg.incFrom hyReg.incTo rfl hyZero
    let p' := parameters q k
    have af (i : Fin 58) (h₁ : i ≠ source) (h₂ : i ≠ stop) (h₃ : i ≠ candidate) (h₄ : i ≠ offset) :
        a.regs i = y.regs i :=
      (Data.set_regs_of_ne h₄ _).trans ((Data.set_regs_of_ne h₃ _).trans
        ((Data.set_regs_of_ne h₂ _).trans (Data.set_regs_of_ne h₁ _)))
    have hSrc : (a.comap bank).regs SelectorIncidence.source = base := by
      change a.regs source = base
      simp +decide [a]
    have hStop : (a.comap bank).regs SelectorIncidence.stop = b := by
      change a.regs stop = b
      simp +decide [a]
    have hreg : Registers (((a.comap bank).comap SelectorIncidence.rankBank).comap SelectorRanks.bank) p' := by
      have hCand : a.regs candidate = k := (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self ..)
      have hOff : a.regs offset = 0 := Data.set_regs_self ..
      refine rekey hyReg.header hCand hOff ?_
      intro r hc hf
      have hlt : (sel r).val < 43 := r.isLt
      have hne (j : Fin 58) (hj : 43 ≤ j.val) : sel r ≠ j := by
        intro he
        have hx := congrArg Fin.val he
        omega
      have hi : Function.Injective sel := (Fin.castAdd_injective 54 4).comp
        ((Fin.castAdd_injective 47 7).comp (Fin.castAdd_injective 43 4))
      exact af (sel r) (hne _ (by decide)) (hne _ (by decide)) (fun he => hc (hi he)) (fun he => hf (hi he))
    have hP' : SelectorCandidate.records p' u ranks xs = row k :=
      same_records q p k u ranks xs hq
    have hout : a.regs dest = out + k * S := by
      rw [af _ (by decide) (by decide) (by decide) (by decide), hyD, hprefix]
    have hcap : a.regs dest + (SelectorCandidate.records p' u ranks xs).length ≤ out + ws.length := by
      rw [hout, hP', hlen', hWhole, Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right S hk) _
    have hReadRows : Block.HoldsList base (xs.flatMap Incidence.words) a.mem := by
      apply hRows.frame
      intro loc hlo hhi
      change y.mem loc = x.mem loc
      apply hyMem loc
      have hLen := RAMDescriptorWriter.records_length (s := 4) xs Incidence.words (fun _ => rfl)
      rw [hLen] at hhi
      rcases hInput with h | h
      · exact .inl (by omega)
      · exact .inr (h.trans hlo)
    have hRankData' : Block.HoldsList rankBase (ranks.map Fin.val) a.mem := by
      apply hRankData.frame
      intro loc _ hhi
      apply hyMem
      left
      rw [List.length_map] at hhi
      omega
    have hWeightData' (v : Incidence m) (hv : v ∈ xs) (j : ℕ) (hj : j ≤ tableHeight m u v.1.stage) :
        a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j) = unset v.1.stage ^ j ∧
          a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j + 1) =
            weight (11440 * u) j (substripLimit v.1.stage u) := by
      let s := v.1.stage
      let addr := CacheSetup.weightBase m weightBase s + 2 * j
      have hlt : addr + 1 < weightBase + 122 * (m + 1) := by
        have hB := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
        rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at hB
        have hj' : j ≤ m := hj.trans (min_le_left ..)
        unfold addr CacheSetup.weightBase
        omega
      have hge : weightBase ≤ addr := by unfold addr CacheSetup.weightBase; omega
      have hs : safe addr ∧ safe (addr + 1) := by
        rcases hProtect with h | h
        · exact ⟨.inl (by omega), .inl (hlt.trans_le h)⟩
        · have h' : out + ws.length ≤ weightBase := h
          exact ⟨.inr (h'.trans hge), .inr ((h'.trans hge).trans (Nat.le_add_right ..))⟩
      change y.mem addr = _ ∧ y.mem (addr + 1) = _
      rw [hyMem _ hs.1, hyMem _ hs.2]
      exact hWeightData v hv j hj
    have hbelow : out ≤ a.regs dest := by rw [hout]; exact Nat.le_add_right ..
    have hp' : p'.m = p.m := show (stable q).m = (stable p).m from congrArg Parameters.m hq
    obtain ⟨b', hb', ⟨v, hvr, hvc, _, hrank, hstop, hw, hstride, hbd, hBhold, hBframe⟩, hbRegs⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 54 4)
        (SelectorCandidate.exec p' xs ranks (a.comap bank) hlen hreg hSrc hStop rfl
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.rankStart)
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.rankLimit)
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.weightStart)
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.weightStride)
          (hp'.symm ▸ hm) (hGap.trans hbelow) (hFit.of_le hcap) hRead
          (by simpa only [p', parameters, Nat.zero_add] using hOffset)
          (hInput.imp (fun h => h.trans hbelow) (hcap.trans ·))
          (hProtect.imp (fun h => h.trans hbelow) (hcap.trans ·))
          hRankData' hReadRows hWeightFit hWeightData' hHeight (fun j l => by
            rw [show p' = parameters q k from rfl, same_params q p k u (xs.get j) j.val hq]
            exact hSpace k hk j l))
    have hg (i : Fin 58) (hi : 54 ≤ i.val) : b'.regs i = a.regs i :=
      hbRegs i (fun j he => by
        have hh := congrArg Fin.val he
        change j.val = i.val at hh
        have := j.isLt
        omega)
    let z := b'.set idx (k + 1)
    have hbi : b'.regs idx = k := (hg _ (by decide)).trans (af _ (by decide) (by decide) (by decide) (by decide))
    have hb1 : b'.regs one = 1 := hvr.c1
    have hAdv : ExecWithin w (ram[idx ← idx + one] : Code .standard 58) b' z 1 := by
      have hf := hCandidate.of_le (Nat.succ_le_of_lt hk)
      ram_eval [z, hbi, hb1, hf]
    have hzf (i : Fin 58) (hi : i ≠ idx) : z.regs i = b'.regs i := Data.set_regs_of_ne hi _
    have hSame : z.comap bank = b'.comap bank := Data.comap_set_of_forall_ne b' idx (k + 1) (fun j he => by
      have hh := congrArg Fin.val he
      change j.val = 54 at hh
      have := j.isLt
      omega)
    have hKeep (i : Fin 58) (hi : 54 ≤ i.val) (hne : i ≠ idx) (hn₁ : i ≠ source) (hn₂ : i ≠ stop)
        (hn₃ : i ≠ candidate) (hn₄ : i ≠ offset) : z.regs i = y.regs i :=
      (hzf i hne).trans ((hg i hi).trans (af i hn₁ hn₂ hn₃ hn₄))
    have hNext : Inputs z v xs ranks base rankBase weightBase := by
      refine ⟨?_, (hKeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyReg.incFrom,
        (hKeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyReg.incTo,
        (hKeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyReg.endCandidate,
        ?_, ?_, ?_, ?_⟩
      · rwa [hSame]
      · change (z.comap bank).regs SelectorIncidence.weights = _
        rwa [hSame]
      · change (z.comap bank).regs SelectorIncidence.stride = _
        rwa [hSame]
      · rwa [hSame]
      · rwa [hSame]
    have hStable : stable v = stable p :=
      (show stable v = stable p' from congrArg (fun p => {p with candidate := 0}) hvc).trans hq
    have haDest : a.regs dest = y.regs dest := af _ (by decide) (by decide) (by decide) (by decide)
    change b'.regs dest = a.regs dest + (SelectorCandidate.records p' u ranks xs).length at hbd
    change Block.HoldsList (a.regs dest) (SelectorCandidate.records p' u ranks xs) b'.mem at hBhold
    change ∀ loc, loc < a.regs dest ∨ a.regs dest + (SelectorCandidate.records p' u ranks xs).length ≤ loc →
      b'.mem loc = y.mem loc at hBframe
    rw [haDest, hP'] at hbd hBhold hBframe
    have hMem : ∀ loc, safe loc → z.mem loc = x.mem loc := by
      intro loc hl
      have hcap' : y.regs dest + (row k).length ≤ out + ws.length := by
        rwa [haDest, hP'] at hcap
      exact (hBframe loc (by unfold safe at hl; omega)).trans (hyMem _ hl)
    exact ⟨z, (ha.seq (hb'.seq hAdv)).mono (by omega), ⟨⟨v, hNext, hStable⟩, hMem⟩,
      Data.set_regs_self .., (hzf _ (by decide)).trans hbd, hBhold, hBframe⟩
  obtain ⟨y, hy, ⟨⟨q, hq, hs⟩, _⟩, hyd, hym, hyf⟩ := RAMDescriptorWriter.stream_exec idx limit dest step
    row R x hR hi ho (fun _ h => h.1.choose_spec.1.endCandidate) hStep
  exact ⟨y, q, by simpa only [code, Nat.add_assoc] using hy, hq, hs, hyd, hym, hyf⟩

def recordsFor (cfg : Config) {m : ℕ} (p : Parameters) (valueAt : Fin 61 → ℕ → ℕ) (ranks : List (Fin letters)) (xs : List (Incidence m)) :=
  (List.range letters).flatMap (fun k => SelectorCandidate.recordsFor cfg (parameters p k) valueAt ranks xs)

theorem records_lengthFor (cfg : Config) {m : ℕ} (p : Parameters) (valueAt : Fin 61 → ℕ → ℕ) (ranks : List (Fin letters)) (xs : List (Incidence m)) :
    (recordsFor cfg p valueAt ranks xs).length = letters * (xs.length * (25 * ranks.length)) := by
  unfold recordsFor
  rw [RAMDescriptorWriter.records_length (s := xs.length * (25 * ranks.length)) _ _
    (fun _ => SelectorCandidate.records_lengthFor cfg ..), List.length_range]

private theorem same_recordsFor (cfg : Config) {m : ℕ} (p q : Parameters) (i : ℕ) (valueAt : Fin 61 → ℕ → ℕ) (ranks : List (Fin letters))
    (xs : List (Incidence m)) (h : stable p = stable q) :
    SelectorCandidate.recordsFor cfg (parameters p i) valueAt ranks xs =
      SelectorCandidate.recordsFor cfg (parameters q i) valueAt ranks xs := by
  have he : ∀ (v : Incidence m) (k : ℕ),
      SelectorCandidate.atIncidenceFor (parameters p i) valueAt v k =
        SelectorCandidate.atIncidenceFor (parameters q i) valueAt v k := by
    intro v k
    cases p
    cases q
    simp only [stable, SelectorCandidate.clearRows, Parameters.mk.injEq] at h
    simp_all [parameters, SelectorCandidate.atIncidenceFor, SelectorIncidence.Parameters.withIncidenceFor,
      SelectorRanks.update]
  unfold SelectorCandidate.recordsFor
  simp only [he]

private theorem same_paramsFor {m : ℕ} (p q : Parameters) (i : ℕ) (valueAt : Fin 61 → ℕ → ℕ) (v : Incidence m) (k : ℕ)
    (h : stable p = stable q) :
    SelectorCandidate.atIncidenceFor (parameters p i) valueAt v k =
      SelectorCandidate.atIncidenceFor (parameters q i) valueAt v k := by
  cases p
  cases q
  simp only [stable, SelectorCandidate.clearRows, Parameters.mk.injEq] at h
  simp_all [parameters, SelectorCandidate.atIncidenceFor, SelectorIncidence.Parameters.withIncidenceFor, SelectorRanks.update]

private theorem rekeyFor (cfg : Config) {p : Parameters} {k : ℕ} {x y : Data 43} (h : RegistersFor cfg x p)
    (hc : y.regs SelectorHeaderWriter.candidate = k) (ho : y.regs SelectorHeaderWriter.offset = 0)
    (hf : ∀ r : Fin 43, r ≠ SelectorHeaderWriter.candidate → r ≠ SelectorHeaderWriter.offset → y.regs r = x.regs r) :
    RegistersFor cfg y (parameters p k) where
  c0 := (hf _ (by decide) (by decide)).trans h.c0
  c1 := (hf _ (by decide) (by decide)).trans h.c1
  c2 := (hf _ (by decide) (by decide)).trans h.c2
  c4 := (hf _ (by decide) (by decide)).trans h.c4
  c6 := (hf _ (by decide) (by decide)).trans h.c6
  c24 := (hf _ (by decide) (by decide)).trans h.c24
  cLetters := (hf _ (by decide) (by decide)).trans h.cLetters
  cOrbit := (hf _ (by decide) (by decide)).trans h.cOrbit
  cOn := (hf _ (by decide) (by decide)).trans h.cOn
  cOff := (hf _ (by decide) (by decide)).trans h.cOff
  hSide := (hf _ (by decide) (by decide)).trans h.hSide
  hRaw := (hf _ (by decide) (by decide)).trans h.hRaw
  hRoutes := (hf _ (by decide) (by decide)).trans h.hRoutes
  hDepth := (hf _ (by decide) (by decide)).trans h.hDepth
  hCandidate := hc
  hTerms := (hf _ (by decide) (by decide)).trans h.hTerms
  hOffset := ho
  hStage := (hf _ (by decide) (by decide)).trans h.hStage
  hFirst := (hf _ (by decide) (by decide)).trans h.hFirst
  hColumn := (hf _ (by decide) (by decide)).trans h.hColumn
  hRank := (hf _ (by decide) (by decide)).trans h.hRank
  hScore := (hf _ (by decide) (by decide)).trans h.hScore
  hUnset := (hf _ (by decide) (by decide)).trans h.hUnset
  hCache := (hf _ (by decide) (by decide)).trans h.hCache
  hTerm := (hf _ (by decide) (by decide)).trans h.hTerm
  hSelector := (hf _ (by decide) (by decide)).trans h.hSelector
  hRankBase := (hf _ (by decide) (by decide)).trans h.hRankBase
  hFixed := (hf _ (by decide) (by decide)).trans h.hFixed

structure InputsFor (cfg : Config) {m : ℕ} (x : Data 58) (p : Parameters) (xs : List (Incidence m))
    (v : List (Fin letters)) (base rankBase weightBase : ℕ) : Prop where
  header : RegistersFor cfg (((x.comap bank).comap SelectorIncidence.rankBank).comap SelectorRanks.bank) p
  incFrom : x.regs incBase = base
  incTo : x.regs incEnd = base + xs.length * 4
  endCandidate : x.regs limit = letters
  weightStart : x.regs weights = weightBase
  weightStride : x.regs stride = 2 * (m + 1)
  rankStart : ((x.comap bank).comap SelectorIncidence.rankBank).regs SelectorRanks.table = rankBase
  rankLimit : ((x.comap bank).comap SelectorIncidence.rankBank).regs SelectorRanks.stop = v.length

set_option maxHeartbeats 2000000 in
/-- The selector output for one depth is linear in its incidence count,
with a constant from the fixed alphabet. -/
theorem execFor (cfg : Config) (valueAt : Fin 61 → ℕ → ℕ) (cap : Fin 61 → ℕ)
    {w m base rankBase weightBase out : ℕ} (hCap : ∀ i, cap i ≤ m) (p : Parameters) (xs : List (Incidence m))
    (ranks : List (Fin letters)) (x : Data 58) (hlen : ranks.length = letters)
    (hr : InputsFor cfg x p xs ranks base rankBase weightBase) (hi : x.regs idx = 0) (ho : x.regs dest = out)
    (hm : 0 < p.m) (hGap : rankBase + ranks.length ≤ out)
    (hFit : Fits w (out + (recordsFor cfg p valueAt ranks xs).length)) (hRead : Fits w (base + xs.length * 4))
    (hOffset : Fits w (xs.length * letters)) (hCandidate : Fits w letters)
    (hInput : base + xs.length * 4 ≤ out ∨ out + (recordsFor cfg p valueAt ranks xs).length ≤ base)
    (hProtect : weightBase + 122 * (m + 1) ≤ out ∨ out + (recordsFor cfg p valueAt ranks xs).length ≤ weightBase)
    (hRankData : Block.HoldsList rankBase (ranks.map Fin.val) x.mem)
    (hRows : Block.HoldsList base (xs.flatMap Incidence.words) x.mem)
    (hWeightFit : Fits w (weightBase + 122 * (m + 1)))
    (hWeightData : ∀ v ∈ xs, ∀ j ≤ cap v.1.stage,
      x.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j) = cfg.unsetValue v.1.stage ^ j ∧
      x.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j + 1) =
        valueAt v.1.stage j)
    (hHeight : ∀ v ∈ xs, 0 < v.1.interval.height ∧ v.1.interval.height ≤ cap v.1.stage)
    (hSpace : ∀ i < letters, ∀ (j : Fin xs.length) (k : Fin ranks.length), SelectorHeaderWriter.SpaceFor cfg w
      (SelectorRanks.update (SelectorCandidate.atIncidenceFor (parameters p i) valueAt (xs.get j) j.val) k.val
        (ranks.get k).val)) :
    ∃ y q, ExecWithin w code x y (((83 * letters + 22) * xs.length + 9) * letters + 2) ∧
      InputsFor cfg y q xs ranks base rankBase weightBase ∧ stable q = stable p ∧
      y.regs dest = out + (recordsFor cfg p valueAt ranks xs).length ∧
      Block.HoldsList out (recordsFor cfg p valueAt ranks xs) y.mem ∧
      ∀ a, a < out ∨ out + (recordsFor cfg p valueAt ranks xs).length ≤ a → y.mem a = x.mem a := by
  let row (k : ℕ) := SelectorCandidate.recordsFor cfg (parameters p k) valueAt ranks xs
  let S := xs.length * (25 * ranks.length)
  let ws := recordsFor cfg p valueAt ranks xs
  let safe (a : ℕ) := a < out ∨ out + ws.length ≤ a
  let R (y : Data 58) :=
    (∃ q, InputsFor cfg y q xs ranks base rankBase weightBase ∧ stable q = stable p) ∧
    ∀ a, safe a → y.mem a = x.mem a
  have hlen' (k : ℕ) : (row k).length = S := SelectorCandidate.records_lengthFor cfg ..
  have hprefix (k : ℕ) : ((List.range k).flatMap row).length = k * S := by
    rw [RAMDescriptorWriter.records_length _ _ hlen', List.length_range]
  have hWhole : ws.length = letters * S := records_lengthFor cfg ..
  have hR : R x := ⟨⟨p, hr, rfl⟩, fun _ _ => rfl⟩
  have hStep (y : Data 58) (hy : R y) (hk : y.regs idx < letters)
      (hyD : y.regs dest = out + ((List.range (y.regs idx)).flatMap row).length) :
      let k := y.regs idx
      let start := y.regs dest
      ∃ z, ExecWithin w step y z ((83 * letters + 22) * xs.length + 7) ∧
        R z ∧ z.regs idx = k + 1 ∧ z.regs dest = start + (row k).length ∧
        Block.HoldsList start (row k) z.mem ∧
        ∀ loc, loc < start ∨ start + (row k).length ≤ loc → z.mem loc = y.mem loc := by
    let k := y.regs idx
    let b := base + xs.length * 4
    obtain ⟨⟨q, hyReg, hq⟩, hyMem⟩ := hy
    let a := (((y.set source base).set stop b).set candidate k).set offset 0
    have hyZero : y.regs zero = 0 := hyReg.header.c0
    have ha : ExecWithin w reset y a 4 := reset_exec y hyReg.incFrom hyReg.incTo rfl hyZero
    let p' := parameters q k
    have af (i : Fin 58) (h₁ : i ≠ source) (h₂ : i ≠ stop) (h₃ : i ≠ candidate) (h₄ : i ≠ offset) :
        a.regs i = y.regs i :=
      (Data.set_regs_of_ne h₄ _).trans ((Data.set_regs_of_ne h₃ _).trans
        ((Data.set_regs_of_ne h₂ _).trans (Data.set_regs_of_ne h₁ _)))
    have hSrc : (a.comap bank).regs SelectorIncidence.source = base := by
      change a.regs source = base
      simp +decide [a]
    have hStop : (a.comap bank).regs SelectorIncidence.stop = b := by
      change a.regs stop = b
      simp +decide [a]
    have hreg : RegistersFor cfg (((a.comap bank).comap SelectorIncidence.rankBank).comap SelectorRanks.bank) p' := by
      have hCand : a.regs candidate = k := (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self ..)
      have hOff : a.regs offset = 0 := Data.set_regs_self ..
      refine rekeyFor cfg hyReg.header hCand hOff ?_
      intro r hc hf
      have hlt : (sel r).val < 43 := r.isLt
      have hne (j : Fin 58) (hj : 43 ≤ j.val) : sel r ≠ j := by
        intro he
        have hx := congrArg Fin.val he
        omega
      have hi : Function.Injective sel := (Fin.castAdd_injective 54 4).comp
        ((Fin.castAdd_injective 47 7).comp (Fin.castAdd_injective 43 4))
      exact af (sel r) (hne _ (by decide)) (hne _ (by decide)) (fun he => hc (hi he)) (fun he => hf (hi he))
    have hP' : SelectorCandidate.recordsFor cfg p' valueAt ranks xs = row k :=
      same_recordsFor cfg q p k valueAt ranks xs hq
    have hout : a.regs dest = out + k * S := by
      rw [af _ (by decide) (by decide) (by decide) (by decide), hyD, hprefix]
    have hcap : a.regs dest + (SelectorCandidate.recordsFor cfg p' valueAt ranks xs).length ≤ out + ws.length := by
      rw [hout, hP', hlen', hWhole, Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right S hk) _
    have hReadRows : Block.HoldsList base (xs.flatMap Incidence.words) a.mem := by
      apply hRows.frame
      intro loc hlo hhi
      change y.mem loc = x.mem loc
      apply hyMem loc
      have hLen := RAMDescriptorWriter.records_length (s := 4) xs Incidence.words (fun _ => rfl)
      rw [hLen] at hhi
      rcases hInput with h | h
      · exact .inl (by omega)
      · exact .inr (h.trans hlo)
    have hRankData' : Block.HoldsList rankBase (ranks.map Fin.val) a.mem := by
      apply hRankData.frame
      intro loc _ hhi
      apply hyMem
      left
      rw [List.length_map] at hhi
      omega
    have hWeightData' (v : Incidence m) (hv : v ∈ xs) (j : ℕ) (hj : j ≤ cap v.1.stage) :
        a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j) = cfg.unsetValue v.1.stage ^ j ∧
          a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * j + 1) =
            valueAt v.1.stage j := by
      let s := v.1.stage
      let addr := CacheSetup.weightBase m weightBase s + 2 * j
      have hlt : addr + 1 < weightBase + 122 * (m + 1) := by
        have hB := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
        rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at hB
        have hj' : j ≤ m := hj.trans (hCap v.1.stage)
        unfold addr CacheSetup.weightBase
        omega
      have hge : weightBase ≤ addr := by unfold addr CacheSetup.weightBase; omega
      have hs : safe addr ∧ safe (addr + 1) := by
        rcases hProtect with h | h
        · exact ⟨.inl (by omega), .inl (hlt.trans_le h)⟩
        · have h' : out + ws.length ≤ weightBase := h
          exact ⟨.inr (h'.trans hge), .inr ((h'.trans hge).trans (Nat.le_add_right ..))⟩
      change y.mem addr = _ ∧ y.mem (addr + 1) = _
      rw [hyMem _ hs.1, hyMem _ hs.2]
      exact hWeightData v hv j hj
    have hbelow : out ≤ a.regs dest := by rw [hout]; exact Nat.le_add_right ..
    have hp' : p'.m = p.m := show (stable q).m = (stable p).m from congrArg Parameters.m hq
    obtain ⟨b', hb', ⟨v, hvr, hvc, _, hrank, hstop, hw, hstride, hbd, hBhold, hBframe⟩, hbRegs⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 54 4)
        (SelectorCandidate.execFor cfg valueAt cap hCap p' xs ranks (a.comap bank) hlen hreg hSrc hStop rfl
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.rankStart)
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.rankLimit)
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.weightStart)
          ((af _ (by decide) (by decide) (by decide) (by decide)).trans hyReg.weightStride)
          (hp'.symm ▸ hm) (hGap.trans hbelow) (hFit.of_le hcap) hRead
          (by simpa only [p', parameters, Nat.zero_add] using hOffset)
          (hInput.imp (fun h => h.trans hbelow) (hcap.trans ·))
          (hProtect.imp (fun h => h.trans hbelow) (hcap.trans ·))
          hRankData' hReadRows hWeightFit hWeightData' hHeight (fun j l => by
            rw [show p' = parameters q k from rfl, same_paramsFor q p k valueAt (xs.get j) j.val hq]
            exact hSpace k hk j l))
    have hg (i : Fin 58) (hi : 54 ≤ i.val) : b'.regs i = a.regs i :=
      hbRegs i (fun j he => by
        have hh := congrArg Fin.val he
        change j.val = i.val at hh
        have := j.isLt
        omega)
    let z := b'.set idx (k + 1)
    have hbi : b'.regs idx = k := (hg _ (by decide)).trans (af _ (by decide) (by decide) (by decide) (by decide))
    have hb1 : b'.regs one = 1 := hvr.c1
    have hAdv : ExecWithin w (ram[idx ← idx + one] : Code .standard 58) b' z 1 := by
      have hf := hCandidate.of_le (Nat.succ_le_of_lt hk)
      ram_eval [z, hbi, hb1, hf]
    have hzf (i : Fin 58) (hi : i ≠ idx) : z.regs i = b'.regs i := Data.set_regs_of_ne hi _
    have hSame : z.comap bank = b'.comap bank := Data.comap_set_of_forall_ne b' idx (k + 1) (fun j he => by
      have hh := congrArg Fin.val he
      change j.val = 54 at hh
      have := j.isLt
      omega)
    have hKeep (i : Fin 58) (hi : 54 ≤ i.val) (hne : i ≠ idx) (hn₁ : i ≠ source) (hn₂ : i ≠ stop)
        (hn₃ : i ≠ candidate) (hn₄ : i ≠ offset) : z.regs i = y.regs i :=
      (hzf i hne).trans ((hg i hi).trans (af i hn₁ hn₂ hn₃ hn₄))
    have hNext : InputsFor cfg z v xs ranks base rankBase weightBase := by
      refine ⟨?_, (hKeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyReg.incFrom,
        (hKeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyReg.incTo,
        (hKeep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hyReg.endCandidate,
        ?_, ?_, ?_, ?_⟩
      · rwa [hSame]
      · change (z.comap bank).regs SelectorIncidence.weights = _
        rwa [hSame]
      · change (z.comap bank).regs SelectorIncidence.stride = _
        rwa [hSame]
      · rwa [hSame]
      · rwa [hSame]
    have hStable : stable v = stable p :=
      (show stable v = stable p' from congrArg (fun p => {p with candidate := 0}) hvc).trans hq
    have haDest : a.regs dest = y.regs dest := af _ (by decide) (by decide) (by decide) (by decide)
    change b'.regs dest = a.regs dest + (SelectorCandidate.recordsFor cfg p' valueAt ranks xs).length at hbd
    change Block.HoldsList (a.regs dest) (SelectorCandidate.recordsFor cfg p' valueAt ranks xs) b'.mem at hBhold
    change ∀ loc, loc < a.regs dest ∨ a.regs dest + (SelectorCandidate.recordsFor cfg p' valueAt ranks xs).length ≤ loc →
      b'.mem loc = y.mem loc at hBframe
    rw [haDest, hP'] at hbd hBhold hBframe
    have hMem : ∀ loc, safe loc → z.mem loc = x.mem loc := by
      intro loc hl
      have hcap' : y.regs dest + (row k).length ≤ out + ws.length := by
        rwa [haDest, hP'] at hcap
      exact (hBframe loc (by unfold safe at hl; omega)).trans (hyMem _ hl)
    exact ⟨z, (ha.seq (hb'.seq hAdv)).mono (by omega), ⟨⟨v, hNext, hStable⟩, hMem⟩,
      Data.set_regs_self .., (hzf _ (by decide)).trans hbd, hBhold, hBframe⟩
  obtain ⟨y, hy, ⟨⟨q, hq, hs⟩, _⟩, hyd, hym, hyf⟩ := RAMDescriptorWriter.stream_exec idx limit dest step
    row R x hR hi ho (fun _ h => h.1.choose_spec.1.endCandidate) hStep
  exact ⟨y, q, by simpa only [code, Nat.add_assoc] using hy, hq, hs, hyd, hym, hyf⟩

end Rubik.Cube.Slotnet61.SelectorDepth
