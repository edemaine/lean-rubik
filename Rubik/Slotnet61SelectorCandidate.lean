module

public import Rubik.Slotnet61SelectorIncidenceWrite
public import Rubik.RAMRegisterHeader
import Mathlib.Tactic

/-! Replay one depth's incidences for a candidate rank. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorCandidate

open Cslib.WordRAM GeometryEnumeration IntegerScores IntegerScores.DepthPass SelectorIncidence
open SelectorHeaderWriter (Parameters Registers Config RegistersFor)

attribute [local irreducible] letters

def rowFields {m : ℕ} (v : Incidence m) : List (Fin 54 × ℕ) :=
  [(stage, v.1.stage.val), (first, v.1.interval.first), (height, v.1.interval.height), (column, v.2.val)]

def registers : List (Fin 54) := [stage, first, height, column]

def code : Code .standard 54 := RAMRegisterHeader.stream source stop one registers SelectorIncidence.code

def clearRows (p : Parameters) : Parameters :=
  { p with offset := 0, columnRank := 0, stage := 0, first := 0, column := 0, score := 0 }

def atIncidence {m : ℕ} (p : Parameters) (u : ℕ) (v : Incidence m) (i : ℕ) : Parameters :=
  SelectorIncidence.Parameters.withIncidence (SelectorRanks.update p (i * letters) 0) v u

theorem same_incidence {m u k : ℕ} (p q : Parameters) (v : Incidence m) (i : ℕ)
    (h : clearRows q = clearRows p) (hoff : q.offset = p.offset + i * letters) (r : ℕ) :
    SelectorRanks.update (SelectorIncidence.Parameters.withIncidence q v u) k r =
      SelectorRanks.update (atIncidence p u v i) k r := by
  cases p
  cases q
  simp only [clearRows, Parameters.mk.injEq] at h
  simp_all [atIncidence, SelectorIncidence.Parameters.withIncidence, SelectorRanks.update]

def records {m : ℕ} (p : Parameters) (u : ℕ) (ranks : List (Fin letters)) (xs : List (Incidence m)) :=
  xs.zipIdx.flatMap fun v => SelectorRanks.records (atIncidence p u v.1 v.2) ranks

theorem records_length {m : ℕ} (p : Parameters) (u : ℕ)
    (ranks : List (Fin letters)) (xs : List (Incidence m)) :
    (records p u ranks xs).length = xs.length * (25 * ranks.length) := by
  unfold records
  rw [RAMDescriptorWriter.records_length (s := 25 * ranks.length) _ _ (fun v => SelectorRanks.records_length _ _),
    List.length_zipIdx]

private theorem rank_records_eq {m : ℕ} (p q : Parameters) (u : ℕ) (ranks : List (Fin letters))
    (v : Incidence m) (k : ℕ) (h : clearRows q = clearRows p) (ho : q.offset = p.offset + k * letters) :
    SelectorRanks.records (SelectorIncidence.Parameters.withIncidence q v u) ranks =
      SelectorRanks.records (atIncidence p u v k) ranks := by
  unfold SelectorRanks.records
  apply List.flatMap_congr
  intro a _
  unfold SelectorRanks.word
  rw [same_incidence p q v k h ho]

private theorem fields_names {m : ℕ} (v : Incidence m) : (rowFields v).map Prod.fst = registers := rfl

private theorem kept_not_field {r : Fin 43} (h : ¬ SelectorIncidence.changed r) :
    headerBank r ∉ registers := by
  have wi : ∀ a b : Fin 43, headerBank a = headerBank b → a = b := fun a b h =>
    Fin.castAdd_injective 43 4 (Fin.castAdd_injective 47 7 h)
  have hheight : headerBank r ≠ height := by
    intro he
    have hh := congrArg Fin.val he
    change r.val = 47 at hh
    omega
  simpa [registers, hheight] using
    And.intro (fun e => h (.inl (wi _ _ e))) (And.intro
      (fun e => h (.inr (.inl (wi _ _ e)))) (fun e => h (.inr (.inr (.inl (wi _ _ e))))))

set_option maxHeartbeats 1300000 in
/-- Write one candidate's complete selector stream by replaying the
incidences. The step allowance is constant because the alphabet is fixed. -/
theorem exec {w m u base rankBase weightBase out : ℕ} (p : Parameters) (xs : List (Incidence m))
    (ranks : List (Fin letters)) (x : Data 54) (hlen : ranks.length = letters)
    (hx : Registers ((x.comap rankBank).comap SelectorRanks.bank) p)
    (hSrc : x.regs source = base) (hStop : x.regs stop = base + xs.length * 4) (hOut : x.regs dest = out)
    (hRank : (x.comap rankBank).regs SelectorRanks.table = rankBase)
    (hRankStop : (x.comap rankBank).regs SelectorRanks.stop = ranks.length)
    (hWeight : x.regs weights = weightBase) (hStride : x.regs stride = 2 * (m + 1))
    (hm : 0 < p.m) (hGap : rankBase + ranks.length ≤ out)
    (hFit : Fits w (out + (records p u ranks xs).length)) (hRead : Fits w (base + xs.length * 4))
    (hOffset : Fits w (p.offset + xs.length * letters))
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
    (hSpace : ∀ (i : Fin xs.length) (k : Fin ranks.length), SelectorHeaderWriter.Space w
      (SelectorRanks.update (atIncidence p u (xs.get i) i.val) k.val (ranks.get k).val)) :
    ∃ y, ExecWithin w code x y ((83 * letters + 22) * xs.length + 2) ∧
      ∃ q, Registers ((y.comap rankBank).comap SelectorRanks.bank) q ∧ clearRows q = clearRows p ∧
      q.offset = p.offset + xs.length * letters ∧
      (y.comap rankBank).regs SelectorRanks.table = rankBase ∧
      (y.comap rankBank).regs SelectorRanks.stop = ranks.length ∧
      y.regs weights = weightBase ∧ y.regs stride = 2 * (m + 1) ∧
      y.regs dest = out + (records p u ranks xs).length ∧
      Block.HoldsList out (records p u ranks xs) y.mem ∧
      ∀ a, a < out ∨ out + (records p u ranks xs).length ≤ a → y.mem a = x.mem a := by
  let written (k : ℕ) := records p u ranks (xs.take k)
  let safe (a : ℕ) := a < out ∨ out + (records p u ranks xs).length ≤ a
  let A := 83 * letters + 22
  let P (k : ℕ) (y : Data 54) :=
    (∃ q, Registers ((y.comap rankBank).comap SelectorRanks.bank) q ∧
      clearRows q = clearRows p ∧ q.offset = p.offset + k * letters) ∧
    (y.comap rankBank).regs SelectorRanks.table = rankBase ∧
    (y.comap rankBank).regs SelectorRanks.stop = ranks.length ∧
    y.regs weights = weightBase ∧ y.regs stride = 2 * (m + 1) ∧
    y.regs dest = out + (written k).length ∧ Block.HoldsList out (written k) y.mem ∧
    ∀ a, safe a → y.mem a = x.mem a
  have hp (k : ℕ) (hk : k < xs.length) :
      written (k + 1) = written k ++ SelectorRanks.records (atIncidence p u xs[k] k) ranks := by
    change records p u ranks (xs.take (k + 1)) = _
    rw [List.take_succ_eq_append_getElem hk]
    unfold written records
    rw [List.zipIdx_append, List.flatMap_append, List.length_take, min_eq_left hk.le, Nat.zero_add]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_singleton]
  have hInit : P 0 x :=
    ⟨⟨p, hx, rfl, by simp⟩, hRank, hRankStop, hWeight, hStride, by simpa only [written, List.take_zero, records, List.zipIdx_nil, List.flatMap_nil,
        List.length_nil, Nat.add_zero] using hOut,
      Block.holdsList_nil out x.mem, fun _ _ => rfl⟩
  have hRows' : ∀ i : Fin xs.length,
      Block.HoldsList (base + i.val * 4) (Incidence.words (xs.get i)) x.mem :=
    (RAMDescriptorWriter.holds_records_iff Incidence.words (fun v => show (Incidence.words v).length = 4 from rfl)).mp hRows
  have hsRows (i : Fin xs.length) (a : ℕ)
      (ha : base + i.val * 4 ≤ a) (ha' : a < base + i.val * 4 + 4) : safe a := by
    have hi := i.isLt
    rcases hInput with h | h <;> unfold safe <;> omega
  have hsWeight (s : Fin 61) (k : ℕ) (hk : k ≤ tableHeight m u s) :
      let b := CacheSetup.weightBase m weightBase s
      b + 2 * k + 1 < weightBase + 122 * (m + 1) ∧ safe (b + 2 * k) ∧ safe (b + 2 * k + 1) := by
    intro b
    have hk' : k ≤ m := hk.trans (min_le_left ..)
    have hle := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
    rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at hle
    have hb : b = weightBase + s.val * (2 * (m + 1)) := rfl
    refine ⟨by omega, ?_, ?_⟩
    all_goals rcases hProtect with h | h <;> unfold safe <;> omega
  have hbody (i : Fin xs.length) (y a : Data 54) (hy : P i.val y) (ham : a.mem = y.mem)
      (hac : a.regs source = base + (i.val + 1) * registers.length)
      (han : a.regs stop = base + xs.length * registers.length) (ha1 : a.regs one = 1)
      (hrf : ∀ j, j ≠ source → j ∉ registers → a.regs j = y.regs j)
      (hrv : ∀ p ∈ rowFields (xs.get i), a.regs p.1 = p.2) :
      ∃ z, ExecWithin w SelectorIncidence.code a z (83 * letters + 11) ∧ P (i.val + 1) z ∧
        z.regs source = a.regs source ∧ z.regs stop = a.regs stop ∧ z.regs one = a.regs one := by
    let v := xs.get i
    let prev := written i.val
    let next := written (i.val + 1)
    let ws := SelectorRanks.records (atIncidence p u v i.val) ranks
    have hnext : next = prev ++ ws := hp i.val i.isLt
    have hnextSize : next.length ≤ (records p u ranks xs).length := by
      change (records p u ranks (xs.take (i.val + 1))).length ≤ _
      simp only [records_length, List.length_take, min_eq_left (Nat.succ_le_of_lt i.isLt)]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    obtain ⟨⟨q, hq, hqc, hqo⟩, hyrank, hystop, hyweights, hystride, hyd, hym, hyf⟩ := hy
    have hd : a.regs dest = out + prev.length := (hrf _ (by decide) (by decide)).trans hyd
    have hrow : Row a v :=
      ⟨hrv (stage, v.1.stage.val) (by simp [rowFields, v]),
       hrv (first, v.1.interval.first) (by simp [rowFields, v]),
       hrv (height, v.1.interval.height) (by simp [rowFields, v]),
       hrv (column, v.2.val) (by simp [rowFields, v])⟩
    have hBank (r : Fin 43) (hr : ¬ SelectorIncidence.changed r) :
        a.regs (headerBank r) = ((y.comap rankBank).comap SelectorRanks.bank).regs r := by
      have hne : headerBank r ≠ source := by
        intro h
        have h' := congrArg Fin.val h
        change r.val = 52 at h'
        omega
      exact hrf _ hne (kept_not_field hr)
    have hRead : Block.HoldsList rankBase (ranks.map Fin.val) a.mem := by
      apply hRankData.frame
      intro loc _ hl
      rw [ham]
      exact hyf _ (.inl (by rw [List.length_map] at hl; omega))
    have hWeightA (k : ℕ) (hk : k ≤ tableHeight m u v.1.stage) :
        a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * k) = unset v.1.stage ^ k ∧
        a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * k + 1) =
          weight (11440 * u) k (substripLimit v.1.stage u) := by
      obtain ⟨_, hl, hr⟩ := hsWeight v.1.stage k hk
      rw [ham, hyf _ hl, hyf _ hr]
      exact hWeightData v (List.get_mem ..) k hk
    have hQm : q.m = p.m := show (clearRows q).m = (clearRows p).m from congrArg Parameters.m hqc
    have hoff : Fits w (q.offset + ranks.length) := hOffset.of_le (by
      rw [hqo, hlen, Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _)
    have hcard : Fits w (a.regs dest + 25 * ranks.length) := hFit.of_le (by
      rw [hd]
      have hlen' : ws.length = 25 * ranks.length := SelectorRanks.records_length _ _
      rw [hnext, List.length_append, hlen'] at hnextSize
      omega)
    obtain ⟨hv₀, hv₁⟩ := hHeight v (List.get_mem ..)
    have hl := (hsWeight v.1.stage v.1.interval.height hv₁).1
    obtain ⟨z, hz, hzr, hzRankStop, hzRank, hzd, hzw, hzf, hregs⟩ :=
      SelectorIncidence.exec q v ranks ((y.comap rankBank).comap SelectorRanks.bank) a hq hBank hrow
        ((hrf _ (by decide) (by decide)).trans hyweights) ((hrf _ (by decide) (by decide)).trans hystride)
        ((hrf _ (by decide) (by decide)).trans hystop) ((hrf _ (by decide) (by decide)).trans hyrank)
        hRead hv₀ hv₁ hWeightA (hWeightFit.of_le hl.le) (hQm.symm ▸ hm)
        (by rw [hd]; omega) hcard hoff (fun k => (same_incidence (u := u) (k := k.val) p q v i.val hqc hqo (ranks.get k).val).symm ▸ hSpace i k)
    let qq := SelectorRanks.update (SelectorIncidence.Parameters.withIncidence q v u) ranks.length
      ((z.comap rankBank).regs SelectorRanks.r)
    have hwords : SelectorRanks.records (SelectorIncidence.Parameters.withIncidence q v u) ranks = ws :=
      rank_records_eq p q u ranks v i.val hqc hqo
    rw [hwords] at hzd hzw hzf
    have hqclear : clearRows qq = clearRows p := hqc
    have hqoffset : qq.offset = p.offset + (i.val + 1) * letters := by
      change q.offset + ranks.length = _
      rw [hqo, hlen, Nat.succ_mul, Nat.add_assoc]
    have hDest : z.regs dest = out + next.length := by
      rw [hzd, hd, hnext, List.length_append, Nat.add_assoc]
    have hPrefix : Block.HoldsList out next z.mem := by
      have hz' := hym.frame (fun loc _ hl => (hzf loc (.inl (by rwa [hd]))).trans (congrFun ham loc))
      rw [hnext]
      exact hz'.append (hd ▸ hzw)
    have hSafe (loc : ℕ) (hl : safe loc) : z.mem loc = x.mem loc := by
      have hN : prev.length + ws.length ≤ (records p u ranks xs).length := by
        rwa [hnext, List.length_append] at hnextSize
      exact (hzf _ (by rw [hd]; unfold safe at hl; omega)).trans ((congrFun ham loc).trans (hyf _ hl))
    have hOne : z.regs one = a.regs one := hzr.c1.trans ha1.symm
    refine ⟨z, by simpa only [hlen] using hz, ⟨⟨qq, hzr, hqclear, hqoffset⟩, hzRank, hzRankStop, ?_, ?_,
      hDest, hPrefix, hSafe⟩, hregs _ (.inl rfl), hregs _ (.inr (.inl rfl)), hOne⟩
    · exact (hregs _ (.inr (.inr (.inl rfl)))).trans ((hrf _ (by decide) (by decide)).trans hyweights)
    · exact (hregs _ (.inr (.inr (.inr rfl)))).trans ((hrf _ (by decide) (by decide)).trans hystride)
  obtain ⟨y, hy, hyP⟩ := RAMRegisterHeader.exec_stream source stop one registers SelectorIncidence.code
    (fun i => rowFields (xs.get i)) P (fun _ => 83 * letters + 11) (fun k => (xs.length - k) * A) x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide) hRead (by
      intro k hk
      have he : xs.length - k = (xs.length - (k + 1)) + 1 := by omega
      conv_rhs => rw [he, Nat.add_mul, Nat.one_mul]
      change 11 + (83 * letters + 11) + (xs.length - (k + 1)) * A ≤ _
      unfold A
      omega) (by
      intro i y hy
      have hMem := (hRows' i).frame (fun a h₁ h₂ => hy.2.2.2.2.2.2.2 a (hsRows i a h₁ h₂))
      exact hMem) hbody (by decide) (by decide) hInit hSrc hStop hx.c1
  obtain ⟨⟨q, hq, hqc, hqo⟩, hyrank, hystop, hyweights, hystride, hyd, hym, hyf⟩ := hyP
  have hpre : written xs.length = records p u ranks xs := by simp only [written, List.take_length]
  rw [hpre] at hyd hym
  exact ⟨y, by simpa only [code, Nat.sub_zero, Nat.mul_comm xs.length A] using hy,
    q, hq, hqc, hqo, hyrank, hystop, hyweights, hystride, hyd, hym, hyf⟩

def atIncidenceFor {m : ℕ} (p : Parameters) (valueAt : Fin 61 → ℕ → ℕ) (v : Incidence m) (i : ℕ) : Parameters :=
  SelectorIncidence.Parameters.withIncidenceFor (SelectorRanks.update p (i * letters) 0) v valueAt

theorem same_incidenceFor {m k : ℕ} (valueAt : Fin 61 → ℕ → ℕ) (p q : Parameters) (v : Incidence m) (i : ℕ)
    (h : clearRows q = clearRows p) (hoff : q.offset = p.offset + i * letters) (r : ℕ) :
    SelectorRanks.update (SelectorIncidence.Parameters.withIncidenceFor q v valueAt) k r =
      SelectorRanks.update (atIncidenceFor p valueAt v i) k r := by
  cases p
  cases q
  simp only [clearRows, Parameters.mk.injEq] at h
  simp_all [atIncidenceFor, SelectorIncidence.Parameters.withIncidenceFor, SelectorRanks.update]

def recordsFor (cfg : Config) {m : ℕ} (p : Parameters) (valueAt : Fin 61 → ℕ → ℕ) (ranks : List (Fin letters)) (xs : List (Incidence m)) :=
  xs.zipIdx.flatMap fun v => SelectorRanks.recordsFor cfg (atIncidenceFor p valueAt v.1 v.2) ranks

theorem records_lengthFor (cfg : Config) {m : ℕ} (p : Parameters) (valueAt : Fin 61 → ℕ → ℕ)
    (ranks : List (Fin letters)) (xs : List (Incidence m)) :
    (recordsFor cfg p valueAt ranks xs).length = xs.length * (25 * ranks.length) := by
  unfold recordsFor
  rw [RAMDescriptorWriter.records_length (s := 25 * ranks.length) _ _ (fun v => SelectorRanks.records_lengthFor cfg _ _),
    List.length_zipIdx]

private theorem rank_records_eqFor (cfg : Config) {m : ℕ} (p q : Parameters) (valueAt : Fin 61 → ℕ → ℕ) (ranks : List (Fin letters))
    (v : Incidence m) (k : ℕ) (h : clearRows q = clearRows p) (ho : q.offset = p.offset + k * letters) :
    SelectorRanks.recordsFor cfg (SelectorIncidence.Parameters.withIncidenceFor q v valueAt) ranks =
      SelectorRanks.recordsFor cfg (atIncidenceFor p valueAt v k) ranks := by
  unfold SelectorRanks.recordsFor
  apply List.flatMap_congr
  intro a _
  unfold SelectorRanks.wordFor
  rw [same_incidenceFor valueAt p q v k h ho]

set_option maxHeartbeats 1300000 in
/-- Write one candidate's complete selector stream by replaying the
incidences. The step allowance is constant because the alphabet is fixed. -/
theorem execFor (cfg : Config) (valueAt : Fin 61 → ℕ → ℕ) (cap : Fin 61 → ℕ)
    {w m base rankBase weightBase out : ℕ} (hcap : ∀ i, cap i ≤ m) (p : Parameters) (xs : List (Incidence m))
    (ranks : List (Fin letters)) (x : Data 54) (hlen : ranks.length = letters)
    (hx : RegistersFor cfg ((x.comap rankBank).comap SelectorRanks.bank) p)
    (hSrc : x.regs source = base) (hStop : x.regs stop = base + xs.length * 4) (hOut : x.regs dest = out)
    (hRank : (x.comap rankBank).regs SelectorRanks.table = rankBase)
    (hRankStop : (x.comap rankBank).regs SelectorRanks.stop = ranks.length)
    (hWeight : x.regs weights = weightBase) (hStride : x.regs stride = 2 * (m + 1))
    (hm : 0 < p.m) (hGap : rankBase + ranks.length ≤ out)
    (hFit : Fits w (out + (recordsFor cfg p valueAt ranks xs).length)) (hRead : Fits w (base + xs.length * 4))
    (hOffset : Fits w (p.offset + xs.length * letters))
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
    (hSpace : ∀ (i : Fin xs.length) (k : Fin ranks.length), SelectorHeaderWriter.SpaceFor cfg w
      (SelectorRanks.update (atIncidenceFor p valueAt (xs.get i) i.val) k.val (ranks.get k).val)) :
    ∃ y, ExecWithin w code x y ((83 * letters + 22) * xs.length + 2) ∧
      ∃ q, RegistersFor cfg ((y.comap rankBank).comap SelectorRanks.bank) q ∧ clearRows q = clearRows p ∧
      q.offset = p.offset + xs.length * letters ∧
      (y.comap rankBank).regs SelectorRanks.table = rankBase ∧
      (y.comap rankBank).regs SelectorRanks.stop = ranks.length ∧
      y.regs weights = weightBase ∧ y.regs stride = 2 * (m + 1) ∧
      y.regs dest = out + (recordsFor cfg p valueAt ranks xs).length ∧
      Block.HoldsList out (recordsFor cfg p valueAt ranks xs) y.mem ∧
      ∀ a, a < out ∨ out + (recordsFor cfg p valueAt ranks xs).length ≤ a → y.mem a = x.mem a := by
  let written (k : ℕ) := recordsFor cfg p valueAt ranks (xs.take k)
  let safe (a : ℕ) := a < out ∨ out + (recordsFor cfg p valueAt ranks xs).length ≤ a
  let A := 83 * letters + 22
  let P (k : ℕ) (y : Data 54) :=
    (∃ q, RegistersFor cfg ((y.comap rankBank).comap SelectorRanks.bank) q ∧
      clearRows q = clearRows p ∧ q.offset = p.offset + k * letters) ∧
    (y.comap rankBank).regs SelectorRanks.table = rankBase ∧
    (y.comap rankBank).regs SelectorRanks.stop = ranks.length ∧
    y.regs weights = weightBase ∧ y.regs stride = 2 * (m + 1) ∧
    y.regs dest = out + (written k).length ∧ Block.HoldsList out (written k) y.mem ∧
    ∀ a, safe a → y.mem a = x.mem a
  have hp (k : ℕ) (hk : k < xs.length) :
      written (k + 1) = written k ++ SelectorRanks.recordsFor cfg (atIncidenceFor p valueAt xs[k] k) ranks := by
    change recordsFor cfg p valueAt ranks (xs.take (k + 1)) = _
    rw [List.take_succ_eq_append_getElem hk]
    unfold written recordsFor
    rw [List.zipIdx_append, List.flatMap_append, List.length_take, min_eq_left hk.le, Nat.zero_add]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_singleton]
  have hInit : P 0 x :=
    ⟨⟨p, hx, rfl, by simp⟩, hRank, hRankStop, hWeight, hStride, by simpa only [written, List.take_zero, recordsFor, List.zipIdx_nil, List.flatMap_nil,
        List.length_nil, Nat.add_zero] using hOut,
      Block.holdsList_nil out x.mem, fun _ _ => rfl⟩
  have hRows' : ∀ i : Fin xs.length,
      Block.HoldsList (base + i.val * 4) (Incidence.words (xs.get i)) x.mem :=
    (RAMDescriptorWriter.holds_records_iff Incidence.words (fun v => show (Incidence.words v).length = 4 from rfl)).mp hRows
  have hsRows (i : Fin xs.length) (a : ℕ)
      (ha : base + i.val * 4 ≤ a) (ha' : a < base + i.val * 4 + 4) : safe a := by
    have hi := i.isLt
    rcases hInput with h | h <;> unfold safe <;> omega
  have hsWeight (s : Fin 61) (k : ℕ) (hk : k ≤ cap s) :
      let b := CacheSetup.weightBase m weightBase s
      b + 2 * k + 1 < weightBase + 122 * (m + 1) ∧ safe (b + 2 * k) ∧ safe (b + 2 * k + 1) := by
    intro b
    have hk' : k ≤ m := hk.trans (hcap s)
    have hle := Nat.mul_le_mul_right (2 * (m + 1)) s.isLt
    rw [Nat.succ_mul, show 61 * (2 * (m + 1)) = 122 * (m + 1) by ring] at hle
    have hb : b = weightBase + s.val * (2 * (m + 1)) := rfl
    refine ⟨by omega, ?_, ?_⟩
    all_goals rcases hProtect with h | h <;> unfold safe <;> omega
  have hbody (i : Fin xs.length) (y a : Data 54) (hy : P i.val y) (ham : a.mem = y.mem)
      (hac : a.regs source = base + (i.val + 1) * registers.length)
      (han : a.regs stop = base + xs.length * registers.length) (ha1 : a.regs one = 1)
      (hrf : ∀ j, j ≠ source → j ∉ registers → a.regs j = y.regs j)
      (hrv : ∀ p ∈ rowFields (xs.get i), a.regs p.1 = p.2) :
      ∃ z, ExecWithin w SelectorIncidence.code a z (83 * letters + 11) ∧ P (i.val + 1) z ∧
        z.regs source = a.regs source ∧ z.regs stop = a.regs stop ∧ z.regs one = a.regs one := by
    let v := xs.get i
    let prev := written i.val
    let next := written (i.val + 1)
    let ws := SelectorRanks.recordsFor cfg (atIncidenceFor p valueAt v i.val) ranks
    have hnext : next = prev ++ ws := hp i.val i.isLt
    have hnextSize : next.length ≤ (recordsFor cfg p valueAt ranks xs).length := by
      change (recordsFor cfg p valueAt ranks (xs.take (i.val + 1))).length ≤ _
      simp only [records_lengthFor, List.length_take, min_eq_left (Nat.succ_le_of_lt i.isLt)]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    obtain ⟨⟨q, hq, hqc, hqo⟩, hyrank, hystop, hyweights, hystride, hyd, hym, hyf⟩ := hy
    have hd : a.regs dest = out + prev.length := (hrf _ (by decide) (by decide)).trans hyd
    have hrow : Row a v :=
      ⟨hrv (stage, v.1.stage.val) (by simp [rowFields, v]),
       hrv (first, v.1.interval.first) (by simp [rowFields, v]),
       hrv (height, v.1.interval.height) (by simp [rowFields, v]),
       hrv (column, v.2.val) (by simp [rowFields, v])⟩
    have hBank (r : Fin 43) (hr : ¬ SelectorIncidence.changed r) :
        a.regs (headerBank r) = ((y.comap rankBank).comap SelectorRanks.bank).regs r := by
      have hne : headerBank r ≠ source := by
        intro h
        have h' := congrArg Fin.val h
        change r.val = 52 at h'
        omega
      exact hrf _ hne (kept_not_field hr)
    have hRead : Block.HoldsList rankBase (ranks.map Fin.val) a.mem := by
      apply hRankData.frame
      intro loc _ hl
      rw [ham]
      exact hyf _ (.inl (by rw [List.length_map] at hl; omega))
    have hWeightA (k : ℕ) (hk : k ≤ cap v.1.stage) :
        a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * k) = cfg.unsetValue v.1.stage ^ k ∧
        a.mem (CacheSetup.weightBase m weightBase v.1.stage + 2 * k + 1) =
          valueAt v.1.stage k := by
      obtain ⟨_, hl, hr⟩ := hsWeight v.1.stage k hk
      rw [ham, hyf _ hl, hyf _ hr]
      exact hWeightData v (List.get_mem ..) k hk
    have hQm : q.m = p.m := show (clearRows q).m = (clearRows p).m from congrArg Parameters.m hqc
    have hoff : Fits w (q.offset + ranks.length) := hOffset.of_le (by
      rw [hqo, hlen, Nat.add_assoc, ← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _)
    have hcard : Fits w (a.regs dest + 25 * ranks.length) := hFit.of_le (by
      rw [hd]
      have hlen' : ws.length = 25 * ranks.length := SelectorRanks.records_lengthFor cfg _ _
      rw [hnext, List.length_append, hlen'] at hnextSize
      omega)
    obtain ⟨hv₀, hv₁⟩ := hHeight v (List.get_mem ..)
    have hl := (hsWeight v.1.stage v.1.interval.height hv₁).1
    obtain ⟨z, hz, hzr, hzRankStop, hzRank, hzd, hzw, hzf, hregs⟩ :=
      SelectorIncidence.execFor cfg valueAt cap q v ranks ((y.comap rankBank).comap SelectorRanks.bank) a hq hBank hrow
        ((hrf _ (by decide) (by decide)).trans hyweights) ((hrf _ (by decide) (by decide)).trans hystride)
        ((hrf _ (by decide) (by decide)).trans hystop) ((hrf _ (by decide) (by decide)).trans hyrank)
        hRead hv₀ hv₁ hWeightA (hWeightFit.of_le hl.le) (hQm.symm ▸ hm)
        (by rw [hd]; omega) hcard hoff (fun k => (same_incidenceFor valueAt (k := k.val) p q v i.val hqc hqo (ranks.get k).val).symm ▸ hSpace i k)
    let qq := SelectorRanks.update (SelectorIncidence.Parameters.withIncidenceFor q v valueAt) ranks.length
      ((z.comap rankBank).regs SelectorRanks.r)
    have hwords : SelectorRanks.recordsFor cfg (SelectorIncidence.Parameters.withIncidenceFor q v valueAt) ranks = ws :=
      rank_records_eqFor cfg p q valueAt ranks v i.val hqc hqo
    rw [hwords] at hzd hzw hzf
    have hqclear : clearRows qq = clearRows p := hqc
    have hqoffset : qq.offset = p.offset + (i.val + 1) * letters := by
      change q.offset + ranks.length = _
      rw [hqo, hlen, Nat.succ_mul, Nat.add_assoc]
    have hDest : z.regs dest = out + next.length := by
      rw [hzd, hd, hnext, List.length_append, Nat.add_assoc]
    have hPrefix : Block.HoldsList out next z.mem := by
      have hz' := hym.frame (fun loc _ hl => (hzf loc (.inl (by rwa [hd]))).trans (congrFun ham loc))
      rw [hnext]
      exact hz'.append (hd ▸ hzw)
    have hSafe (loc : ℕ) (hl : safe loc) : z.mem loc = x.mem loc := by
      have hN : prev.length + ws.length ≤ (recordsFor cfg p valueAt ranks xs).length := by
        rwa [hnext, List.length_append] at hnextSize
      exact (hzf _ (by rw [hd]; unfold safe at hl; omega)).trans ((congrFun ham loc).trans (hyf _ hl))
    have hOne : z.regs one = a.regs one := hzr.c1.trans ha1.symm
    refine ⟨z, by simpa only [hlen] using hz, ⟨⟨qq, hzr, hqclear, hqoffset⟩, hzRank, hzRankStop, ?_, ?_,
      hDest, hPrefix, hSafe⟩, hregs _ (.inl rfl), hregs _ (.inr (.inl rfl)), hOne⟩
    · exact (hregs _ (.inr (.inr (.inl rfl)))).trans ((hrf _ (by decide) (by decide)).trans hyweights)
    · exact (hregs _ (.inr (.inr (.inr rfl)))).trans ((hrf _ (by decide) (by decide)).trans hystride)
  obtain ⟨y, hy, hyP⟩ := RAMRegisterHeader.exec_stream source stop one registers SelectorIncidence.code
    (fun i => rowFields (xs.get i)) P (fun _ => 83 * letters + 11) (fun k => (xs.length - k) * A) x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide) hRead (by
      intro k hk
      have he : xs.length - k = (xs.length - (k + 1)) + 1 := by omega
      conv_rhs => rw [he, Nat.add_mul, Nat.one_mul]
      change 11 + (83 * letters + 11) + (xs.length - (k + 1)) * A ≤ _
      unfold A
      omega) (by
      intro i y hy
      have hMem := (hRows' i).frame (fun a h₁ h₂ => hy.2.2.2.2.2.2.2 a (hsRows i a h₁ h₂))
      exact hMem) hbody (by decide) (by decide) hInit hSrc hStop hx.c1
  obtain ⟨⟨q, hq, hqc, hqo⟩, hyrank, hystop, hyweights, hystride, hyd, hym, hyf⟩ := hyP
  have hpre : written xs.length = recordsFor cfg p valueAt ranks xs := by simp only [written, List.take_length]
  rw [hpre] at hyd hym
  exact ⟨y, by simpa only [code, Nat.sub_zero, Nat.mul_comm xs.length A] using hy,
    q, hq, hqc, hqo, hyrank, hystop, hyweights, hystride, hyd, hym, hyf⟩

end Rubik.Cube.Slotnet61.SelectorCandidate
