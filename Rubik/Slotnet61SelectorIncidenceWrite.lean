module

public import Rubik.Slotnet61SelectorIncidences
public import Rubik.Slotnet61SelectorWeightRead
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Translate a loaded incidence to the selector's complete run of headers. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorIncidence

open Cslib.WordRAM GeometryEnumeration IntegerScores

abbrev dest := headerBank SelectorHeaderWriter.dest

def code : Code .standard 54 := .seq read (SelectorRanks.code.rename rankBank)

def Parameters.withIncidence {m : ℕ} (p : SelectorHeaderWriter.Parameters) (v : Incidence m) (u : ℕ) :
    SelectorHeaderWriter.Parameters :=
  { p with
    stage := v.1.stage
    first := v.1.interval.first
    column := v.2.val
    score := weight (11440 * u) v.1.interval.height (substripLimit v.1.stage u) }

def changed (i : Fin 43) : Prop :=
  i = SelectorHeaderWriter.stage ∨ i = SelectorHeaderWriter.first ∨ i = SelectorHeaderWriter.column ∨
    i = SelectorHeaderWriter.score ∨ i = SelectorHeaderWriter.unsetWord

private theorem refilled {m u : ℕ} {q : SelectorHeaderWriter.Parameters} (v : Incidence m)
    (x y : Data 43) (h : SelectorHeaderWriter.Registers x q)
    (hstage : y.regs SelectorHeaderWriter.stage = v.1.stage.val)
    (hfirst : y.regs SelectorHeaderWriter.first = v.1.interval.first)
    (hcolumn : y.regs SelectorHeaderWriter.column = v.2.val)
    (hscore : y.regs SelectorHeaderWriter.score = weight (11440 * u) v.1.interval.height (substripLimit v.1.stage u))
    (hunset : y.regs SelectorHeaderWriter.unsetWord = unset v.1.stage)
    (hregs : ∀ i, ¬ changed i → y.regs i = x.regs i) :
    SelectorHeaderWriter.Registers y (Parameters.withIncidence q v u) where
  c0 := (hregs _ (by unfold changed; decide)).trans h.c0
  c1 := (hregs _ (by unfold changed; decide)).trans h.c1
  c2 := (hregs _ (by unfold changed; decide)).trans h.c2
  c4 := (hregs _ (by unfold changed; decide)).trans h.c4
  c6 := (hregs _ (by unfold changed; decide)).trans h.c6
  c24 := (hregs _ (by unfold changed; decide)).trans h.c24
  cLetters := (hregs _ (by unfold changed; decide)).trans h.cLetters
  cOrbit := (hregs _ (by unfold changed; decide)).trans h.cOrbit
  cOn := (hregs _ (by unfold changed; decide)).trans h.cOn
  cOff := (hregs _ (by unfold changed; decide)).trans h.cOff
  hSide := (hregs _ (by unfold changed; decide)).trans h.hSide
  hRaw := (hregs _ (by unfold changed; decide)).trans h.hRaw
  hRoutes := (hregs _ (by unfold changed; decide)).trans h.hRoutes
  hDepth := (hregs _ (by unfold changed; decide)).trans h.hDepth
  hCandidate := (hregs _ (by unfold changed; decide)).trans h.hCandidate
  hTerms := (hregs _ (by unfold changed; decide)).trans h.hTerms
  hOffset := (hregs _ (by unfold changed; decide)).trans h.hOffset
  hStage := hstage
  hFirst := hfirst
  hColumn := hcolumn
  hRank := (hregs _ (by unfold changed; decide)).trans h.hRank
  hScore := hscore
  hUnset := hunset
  hCache := (hregs _ (by unfold changed; decide)).trans h.hCache
  hTerm := (hregs _ (by unfold changed; decide)).trans h.hTerm
  hSelector := (hregs _ (by unfold changed; decide)).trans h.hSelector
  hRankBase := (hregs _ (by unfold changed; decide)).trans h.hRankBase
  hFixed := (hregs _ (by unfold changed; decide)).trans h.hFixed

structure Row {m : ℕ} (x : Data 54) (v : Incidence m) : Prop where
  stageVal : x.regs stage = v.1.stage.val
  startRow : x.regs first = v.1.interval.first
  numRows : x.regs height = v.1.interval.height
  columnVal : x.regs column = v.2.val

set_option maxHeartbeats 1000000 in
/-- Obtain the stage weights, then write all column-letter headers for a
single loaded incidence and candidate. -/
theorem exec {w m u cacheBase rankBase : ℕ} (p : SelectorHeaderWriter.Parameters) (v : Incidence m)
    (ranks : List (Fin letters)) (old : Data 43) (x : Data 54)
    (hold : SelectorHeaderWriter.Registers old p)
    (hframe : ∀ i, ¬ changed i → x.regs (headerBank i) = old.regs i)
    (hr : Row x v) (hw : x.regs weights = cacheBase) (hstride : x.regs stride = 2 * (m + 1))
    (hstop : (x.comap rankBank).regs SelectorRanks.stop = ranks.length)
    (hrank : (x.comap rankBank).regs SelectorRanks.table = rankBase)
    (hdata : Block.HoldsList rankBase (ranks.map Fin.val) x.mem)
    (hpos : 0 < v.1.interval.height) (hlim : v.1.interval.height ≤ tableHeight m u v.1.stage)
    (hmem : ∀ j ≤ tableHeight m u v.1.stage,
      x.mem (CacheSetup.weightBase m cacheBase v.1.stage + 2 * j) = unset v.1.stage ^ j ∧
      x.mem (CacheSetup.weightBase m cacheBase v.1.stage + 2 * j + 1) =
        weight (11440 * u) j (substripLimit v.1.stage u))
    (hfit : Fits w (CacheSetup.weightBase m cacheBase v.1.stage + 2 * v.1.interval.height + 1))
    (hm : 0 < p.m) (hgap : rankBase + ranks.length ≤ x.regs dest)
    (hf : Fits w (x.regs dest + 25 * ranks.length)) (hoff : Fits w (p.offset + ranks.length))
    (hspace : ∀ k : Fin ranks.length, SelectorHeaderWriter.Space w
      (SelectorRanks.update (Parameters.withIncidence p v u) k.val (ranks.get k).val)) :
    let q := Parameters.withIncidence p v u
    let words := SelectorRanks.records q ranks
    ∃ y, ExecWithin w code x y (83 * ranks.length + 11) ∧
      SelectorHeaderWriter.Registers ((y.comap rankBank).comap SelectorRanks.bank)
        (SelectorRanks.update q ranks.length ((y.comap rankBank).regs SelectorRanks.r)) ∧
      (y.comap rankBank).regs SelectorRanks.stop = ranks.length ∧
      (y.comap rankBank).regs SelectorRanks.table = rankBase ∧
      y.regs dest = x.regs dest + words.length ∧ Block.HoldsList (x.regs dest) words y.mem ∧
      (∀ a, a < x.regs dest ∨ x.regs dest + words.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i, i = source ∨ i = stop ∨ i = weights ∨ i = stride → y.regs i = x.regs i := by
  intro q ws
  obtain ⟨a, ha, ham, hau, has, hac, har⟩ := read_exec v.1.stage x hr.stageVal hw hstride hr.numRows
    ((hframe _ (by unfold changed; decide)).trans hold.c0)
    ((hframe _ (by unfold changed; decide)).trans hold.c1)
    ((hframe _ (by unfold changed; decide)).trans hold.c2) hfit hpos hlim hmem
  have hfixed (i : Fin 43) (hi : ¬ changed i) :
      ((a.comap rankBank).comap SelectorRanks.bank).regs i = old.regs i := by
    have hbound : (headerBank i).val < 43 := i.isLt
    have hn (j : Fin 54) (hj : 43 ≤ j.val) : headerBank i ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      omega
    exact (har _ (hn _ (by decide)) (hn _ (by decide))
      (fun he => hi (.inr (.inr (.inr (.inr
        (Fin.castAdd_injective 43 4 (Fin.castAdd_injective 47 7 he)))))))
      (fun he => hi (.inr (.inr (.inr (.inl
        (Fin.castAdd_injective 43 4 (Fin.castAdd_injective 47 7 he))))))) (hn _ (by decide))).trans
      (hframe i hi)
  have haq : SelectorHeaderWriter.Registers ((a.comap rankBank).comap SelectorRanks.bank) q :=
    refilled v old _ hold
      ((har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.stageVal)
      ((har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.startRow)
      ((har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.columnVal)
      has hau hfixed
  have had : a.regs dest = x.regs dest := har _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hst : (a.comap rankBank).regs SelectorRanks.stop = ranks.length :=
    (har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstop
  have htab : (a.comap rankBank).regs SelectorRanks.table = rankBase :=
    (har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrank
  have hao : (a.comap rankBank).regs SelectorRanks.out = x.regs dest := had
  obtain ⟨y, hy, ⟨hyR, hyStop, hyTable, hyd, hym, hyf⟩, hyReg⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 47 7)
      (SelectorRanks.exec q ranks (a.comap rankBank) haq hac hst htab hao hm hgap hf hoff hspace (ham.symm ▸ hdata))
  refine ⟨y, (ha.seq hy).mono (by omega), hyR, hyStop, hyTable, hyd, hym, ?_, ?_⟩
  · intro loc hl
    exact (hyf loc hl).trans (congrFun ham loc)
  · intro i hi
    have hge : 47 ≤ i.val := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    have hne (j : Fin 54) (hj : j.val < 47) : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have h₀ : i ≠ start := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    have h₁ : i ≠ address := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    exact (hyReg _ (fun k he => by
      have hk := k.isLt
      have h' := congrArg Fin.val he
      change k.val = i.val at h'
      omega)).trans
      (har _ h₀ h₁ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)))

def Parameters.withIncidenceFor {m : ℕ} (p : SelectorHeaderWriter.Parameters) (v : Incidence m) (valueAt : Fin 61 → ℕ → ℕ) :
    SelectorHeaderWriter.Parameters :=
  { p with
    stage := v.1.stage
    first := v.1.interval.first
    column := v.2.val
    score := valueAt v.1.stage v.1.interval.height }

private theorem refilledFor (cfg : SelectorHeaderWriter.Config)
    (valueAt : Fin 61 → ℕ → ℕ) {m : ℕ} {q : SelectorHeaderWriter.Parameters} (v : Incidence m)
    (x y : Data 43) (h : SelectorHeaderWriter.RegistersFor cfg x q)
    (hstage : y.regs SelectorHeaderWriter.stage = v.1.stage.val)
    (hfirst : y.regs SelectorHeaderWriter.first = v.1.interval.first)
    (hcolumn : y.regs SelectorHeaderWriter.column = v.2.val)
    (hscore : y.regs SelectorHeaderWriter.score = valueAt v.1.stage v.1.interval.height)
    (hunset : y.regs SelectorHeaderWriter.unsetWord = cfg.unsetValue v.1.stage)
    (hregs : ∀ i, ¬ changed i → y.regs i = x.regs i) :
    SelectorHeaderWriter.RegistersFor cfg y (Parameters.withIncidenceFor q v valueAt) where
  c0 := (hregs _ (by unfold changed; decide)).trans h.c0
  c1 := (hregs _ (by unfold changed; decide)).trans h.c1
  c2 := (hregs _ (by unfold changed; decide)).trans h.c2
  c4 := (hregs _ (by unfold changed; decide)).trans h.c4
  c6 := (hregs _ (by unfold changed; decide)).trans h.c6
  c24 := (hregs _ (by unfold changed; decide)).trans h.c24
  cLetters := (hregs _ (by unfold changed; decide)).trans h.cLetters
  cOrbit := (hregs _ (by unfold changed; decide)).trans h.cOrbit
  cOn := (hregs _ (by unfold changed; decide)).trans h.cOn
  cOff := (hregs _ (by unfold changed; decide)).trans h.cOff
  hSide := (hregs _ (by unfold changed; decide)).trans h.hSide
  hRaw := (hregs _ (by unfold changed; decide)).trans h.hRaw
  hRoutes := (hregs _ (by unfold changed; decide)).trans h.hRoutes
  hDepth := (hregs _ (by unfold changed; decide)).trans h.hDepth
  hCandidate := (hregs _ (by unfold changed; decide)).trans h.hCandidate
  hTerms := (hregs _ (by unfold changed; decide)).trans h.hTerms
  hOffset := (hregs _ (by unfold changed; decide)).trans h.hOffset
  hStage := hstage
  hFirst := hfirst
  hColumn := hcolumn
  hRank := (hregs _ (by unfold changed; decide)).trans h.hRank
  hScore := hscore
  hUnset := hunset
  hCache := (hregs _ (by unfold changed; decide)).trans h.hCache
  hTerm := (hregs _ (by unfold changed; decide)).trans h.hTerm
  hSelector := (hregs _ (by unfold changed; decide)).trans h.hSelector
  hRankBase := (hregs _ (by unfold changed; decide)).trans h.hRankBase
  hFixed := (hregs _ (by unfold changed; decide)).trans h.hFixed

set_option maxHeartbeats 1000000 in
/-- Obtain the stage weights, then write all column-letter headers for a
single loaded incidence and candidate. -/
theorem execFor {w m cacheBase rankBase : ℕ} (cfg : SelectorHeaderWriter.Config)
    (valueAt : Fin 61 → ℕ → ℕ) (cap : Fin 61 → ℕ) (p : SelectorHeaderWriter.Parameters) (v : Incidence m)
    (ranks : List (Fin letters)) (old : Data 43) (x : Data 54)
    (hold : SelectorHeaderWriter.RegistersFor cfg old p)
    (hframe : ∀ i, ¬ changed i → x.regs (headerBank i) = old.regs i)
    (hr : Row x v) (hw : x.regs weights = cacheBase) (hstride : x.regs stride = 2 * (m + 1))
    (hstop : (x.comap rankBank).regs SelectorRanks.stop = ranks.length)
    (hrank : (x.comap rankBank).regs SelectorRanks.table = rankBase)
    (hdata : Block.HoldsList rankBase (ranks.map Fin.val) x.mem)
    (hpos : 0 < v.1.interval.height) (hlim : v.1.interval.height ≤ cap v.1.stage)
    (hmem : ∀ j ≤ cap v.1.stage,
      x.mem (CacheSetup.weightBase m cacheBase v.1.stage + 2 * j) = cfg.unsetValue v.1.stage ^ j ∧
      x.mem (CacheSetup.weightBase m cacheBase v.1.stage + 2 * j + 1) =
        valueAt v.1.stage j)
    (hfit : Fits w (CacheSetup.weightBase m cacheBase v.1.stage + 2 * v.1.interval.height + 1))
    (hm : 0 < p.m) (hgap : rankBase + ranks.length ≤ x.regs dest)
    (hf : Fits w (x.regs dest + 25 * ranks.length)) (hoff : Fits w (p.offset + ranks.length))
    (hspace : ∀ k : Fin ranks.length, SelectorHeaderWriter.SpaceFor cfg w
      (SelectorRanks.update (Parameters.withIncidenceFor p v valueAt) k.val (ranks.get k).val)) :
    let q := Parameters.withIncidenceFor p v valueAt
    let words := SelectorRanks.recordsFor cfg q ranks
    ∃ y, ExecWithin w code x y (83 * ranks.length + 11) ∧
      SelectorHeaderWriter.RegistersFor cfg ((y.comap rankBank).comap SelectorRanks.bank)
        (SelectorRanks.update q ranks.length ((y.comap rankBank).regs SelectorRanks.r)) ∧
      (y.comap rankBank).regs SelectorRanks.stop = ranks.length ∧
      (y.comap rankBank).regs SelectorRanks.table = rankBase ∧
      y.regs dest = x.regs dest + words.length ∧ Block.HoldsList (x.regs dest) words y.mem ∧
      (∀ a, a < x.regs dest ∨ x.regs dest + words.length ≤ a → y.mem a = x.mem a) ∧
      ∀ i, i = source ∨ i = stop ∨ i = weights ∨ i = stride → y.regs i = x.regs i := by
  intro q ws
  obtain ⟨a, ha, ham, hau, has, hac, har⟩ := read_execFor v.1.stage x (cap v.1.stage)
    (cfg.unsetValue v.1.stage) (valueAt v.1.stage) hr.stageVal hw hstride hr.numRows
    ((hframe _ (by unfold changed; decide)).trans hold.c0)
    ((hframe _ (by unfold changed; decide)).trans hold.c1)
    ((hframe _ (by unfold changed; decide)).trans hold.c2) hfit hpos hlim hmem
  have hfixed (i : Fin 43) (hi : ¬ changed i) :
      ((a.comap rankBank).comap SelectorRanks.bank).regs i = old.regs i := by
    have hbound : (headerBank i).val < 43 := i.isLt
    have hn (j : Fin 54) (hj : 43 ≤ j.val) : headerBank i ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      omega
    exact (har _ (hn _ (by decide)) (hn _ (by decide))
      (fun he => hi (.inr (.inr (.inr (.inr
        (Fin.castAdd_injective 43 4 (Fin.castAdd_injective 47 7 he)))))))
      (fun he => hi (.inr (.inr (.inr (.inl
        (Fin.castAdd_injective 43 4 (Fin.castAdd_injective 47 7 he))))))) (hn _ (by decide))).trans
      (hframe i hi)
  have haq : SelectorHeaderWriter.RegistersFor cfg ((a.comap rankBank).comap SelectorRanks.bank) q :=
    refilledFor cfg valueAt v old _ hold
      ((har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.stageVal)
      ((har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.startRow)
      ((har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr.columnVal)
      has hau hfixed
  have had : a.regs dest = x.regs dest := har _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hst : (a.comap rankBank).regs SelectorRanks.stop = ranks.length :=
    (har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hstop
  have htab : (a.comap rankBank).regs SelectorRanks.table = rankBase :=
    (har _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrank
  have hao : (a.comap rankBank).regs SelectorRanks.out = x.regs dest := had
  obtain ⟨y, hy, ⟨hyR, hyStop, hyTable, hyd, hym, hyf⟩, hyReg⟩ :=
    ExecWithin.rename_post (Fin.castAdd_injective 47 7)
      (SelectorRanks.execFor cfg q ranks (a.comap rankBank) haq hac hst htab hao hm hgap hf hoff hspace (ham.symm ▸ hdata))
  refine ⟨y, (ha.seq hy).mono (by omega), hyR, hyStop, hyTable, hyd, hym, ?_, ?_⟩
  · intro loc hl
    exact (hyf loc hl).trans (congrFun ham loc)
  · intro i hi
    have hge : 47 ≤ i.val := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    have hne (j : Fin 54) (hj : j.val < 47) : i ≠ j := fun h => by have := congrArg Fin.val h; omega
    have h₀ : i ≠ start := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    have h₁ : i ≠ address := by rcases hi with rfl | rfl | rfl | rfl <;> decide
    exact (hyReg _ (fun k he => by
      have hk := k.isLt
      have h' := congrArg Fin.val he
      change k.val = i.val at h'
      omega)).trans
      (har _ h₀ h₁ (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide)))

end Rubik.Cube.Slotnet61.SelectorIncidence
