module

public import Rubik.Slotnet61SelectorStream
public import Rubik.Slotnet61DepthHeaderSetup
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! From the grid schedule, produce both kinds of selector descriptors
for a depth. The incidence buffer is reused at the next depth. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorWorker

open Cslib.WordRAM GeometryEnumeration IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

abbrev scanBank (i : Fin 24) : Fin 100 := Fin.castAdd 76 i
def headerBank (i : Fin 18) : Fin 100 := Fin.castAdd 58 (Fin.natAdd 24 i)
abbrev selectBank (i : Fin 58) : Fin 100 := Fin.natAdd 42 i

abbrev scanEnd := scanBank GridIncidenceScan.dest
abbrev headerEnd := headerBank DepthHeaderSetup.incEnd
abbrev selectEnd := selectBank SelectorDepth.incEnd
abbrev selectorDest := selectBank SelectorDepth.dest
abbrev termCountReg := selectBank (SelectorDepth.sel SelectorHeaderWriter.terms)
abbrev termBaseReg := selectBank (SelectorDepth.sel SelectorHeaderWriter.termBase)
abbrev selectorBaseReg := selectBank (SelectorDepth.sel SelectorHeaderWriter.selectorBase)

def transferExtent : Code .standard 100 := ram[headerEnd ← scanEnd]

abbrev headerCount := headerBank DepthHeaderSetup.count
abbrev headerTerm := headerBank DepthHeaderSetup.termAddr
abbrev headerSelector := headerBank DepthHeaderSetup.selectorAddr

def transferHeader : Code .standard 100 := ram[
  selectEnd ← scanEnd;
  termCountReg ← headerCount;
  termBaseReg ← headerTerm;
  selectorBaseReg ← headerSelector ]

def code : Code .standard 100 := .seq (GridIncidenceScan.code.rename scanBank)
  (.seq transferExtent (.seq (DepthHeaderSetup.code.rename headerBank)
    (.seq transferHeader (SelectorDepth.code.rename selectBank))))

def selectFields (a : Data 58) (e n t s : ℕ) : Data 58 :=
  a.set SelectorDepth.incEnd e
    |>.set (SelectorDepth.sel SelectorHeaderWriter.terms) n
    |>.set (SelectorDepth.sel SelectorHeaderWriter.termBase) t
    |>.set (SelectorDepth.sel SelectorHeaderWriter.selectorBase) s

private theorem header_inj : Function.Injective headerBank :=
  (Fin.castAdd_injective 42 58).comp (Fin.natAdd_injective 18 24)

private theorem header_range (i : Fin 18) : 24 ≤ (headerBank i).val ∧ (headerBank i).val < 42 := by
  have hi := i.isLt
  change 24 ≤ 24 + i.val ∧ 24 + i.val < 42
  omega

private theorem header_ne_scan (i : Fin 18) (j : Fin 24) : headerBank i ≠ scanBank j := by
  have hs := j.isLt
  have hh := (header_range i).1
  intro he
  have hv := congrArg Fin.val he
  change (headerBank i).val = j.val at hv
  omega

private theorem select_ne_scan (i : Fin 58) (j : Fin 24) : selectBank i ≠ scanBank j := by
  have hs := j.isLt
  intro he
  have hv := congrArg Fin.val he
  change 42 + i.val = j.val at hv
  omega

private theorem select_ne_header (i : Fin 58) (j : Fin 18) : selectBank i ≠ headerBank j := by
  have hh := (header_range j).2
  intro he
  have hv := congrArg Fin.val he
  change 42 + i.val = (headerBank j).val at hv
  omega

private theorem incidence_sparse {m d u W : ℕ} {hd : d ≤ m} {j : Fin m} {a : Incidence m}
    (ha : a ∈ incidences hd u W j) : a.1.stage ∈ sparseStages := by
  obtain ⟨k, _, h⟩ := List.mem_flatMap.mp (mem_incidences ha).1
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, he⟩ := List.mem_map.mp h
  have hstage := congrArg Block.stage he
  exact hstage ▸ hi

private theorem header_inputs {m origin j base n : ℕ} (x y : Data 18)
    (hx : DepthHeaderSetup.Inputs x origin m j base 0)
    (hEnd : y.regs DepthHeaderSetup.incEnd = base + 4 * n)
    (hf : ∀ i, i ≠ DepthHeaderSetup.incEnd → y.regs i = x.regs i) :
    DepthHeaderSetup.Inputs y origin m j base n := by
  exact ⟨(hf _ (by decide)).trans hx.fromInc, hEnd, (hf _ (by decide)).trans hx.alphabet,
    (hf _ (by decide)).trans hx.row, (hf _ (by decide)).trans hx.termStride,
    (hf _ (by decide)).trans hx.selectorStride, (hf _ (by decide)).trans hx.termStart,
    (hf _ (by decide)).trans hx.selectorStart, (hf _ (by decide)).trans hx.base,
    (hf _ (by decide)).trans hx.c1, (hf _ (by decide)).trans hx.c3, (hf _ (by decide)).trans hx.c4⟩

private theorem select_inputs {x y : Data 58} {m : ℕ} {p : SelectorHeaderWriter.Parameters}
    {xs : List (Incidence m)} {rs : List (Fin letters)} {b br bw : ℕ}
    (hx : SelectorDepth.Inputs x p xs rs b br bw) (h : y.regs = x.regs) :
    SelectorDepth.Inputs y p xs rs b br bw := by
  cases x with
  | mk xr xm =>
    cases y with
    | mk yr ym =>
      change yr = xr at h
      subst yr
      obtain ⟨⟨a, b, c, d, e, f, g, i, j, k, l, n, o, p, q, r, s, t, u, v, w, aa, bb, cc, dd, ee, ff, gg⟩,
        ha,hb,hc,hd,he,hf,hg⟩ := hx
      exact ⟨⟨a,b,c,d,e,f,g,i,j,k,l,n,o,p,q,r,s,t,u,v,w,aa,bb,cc,dd,ee,ff,gg⟩,ha,hb,hc,hd,he,hf,hg⟩

private theorem layout_bounds {m origin : ℕ} (j : Fin m) :
    cacheStart origin m ≤ DepthPass.wordLimit origin m ∧
    DepthHeaderSetup.termBase origin m j.val ≤ DepthPass.wordLimit origin m ∧
    DepthHeaderSetup.selectorBase origin m j.val ≤ DepthPass.wordLimit origin m ∧
    origin + 3 * j.val + 3 ≤ DepthPass.wordLimit origin m ∧
    depthCapacity m ≤ DepthPass.wordLimit origin m := by
  have ht : j.val * (4 * depthCapacity m) ≤ (m + 1) * (4 * depthCapacity m) :=
    Nat.mul_le_mul_right _ (j.isLt.le.trans (Nat.le_succ m))
  have hs := Nat.mul_le_mul_right (2 * depthCapacity m) j.isLt.le
  have hc : 4 * depthCapacity m ≤ (m + 1) * (4 * depthCapacity m) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  unfold DepthHeaderSetup.termBase DepthHeaderSetup.selectorBase DepthPass.wordLimit termStart selectorStart
  have hb : origin + 4 * m ≤ cacheStart origin m := Nat.le_add_right ..
  have hj := j.isLt
  omega

set_option maxHeartbeats 2500000 in
/-- Scan a depth and produce its header and selector descriptors. The setup
computes the term count from the actual extent of the incidence stream. -/
theorem exec {w origin raw routes gridBase scratch rankBase weightBase out : ℕ}
    (l : GridStep.Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit) (hW : 0 < l.superWidth)
    (rank : EvenWires ≃ Fin letters) (j : Fin l.side) (x : Data 100)
    (hScan : GridIncidenceScan.Registers (x.comap scanBank) l j gridBase
      (GridJobs.jobs hd l.unit l.superWidth).length)
    (hScanIndex : (x.comap scanBank).regs GridIncidenceScan.index = 0)
    (hScanOut : x.regs scanEnd = scratch)
    (hHeader : DepthHeaderSetup.Inputs (x.comap headerBank) origin l.side j.val scratch 0)
    (hSelectIndex : (x.comap selectBank).regs SelectorDepth.idx = 0)
    (hOut : x.regs selectorDest = out)
    (hSelect : let xs := incidences hd l.unit l.superWidth j
      let total := xs.length * letters
      let q := SelectorCandidate.parameters l.side raw routes origin j.val 0 total
      SelectorDepth.Inputs
        (selectFields (x.comap selectBank) (scratch + 4 * xs.length) total
          (DepthHeaderSetup.termBase origin l.side j.val) (DepthHeaderSetup.selectorBase origin l.side j.val))
        q xs (columnRanks rank) scratch rankBase weightBase)
    (hCoords : Fits w (l.side + l.superWidth)) (hScratch : Fits w (scratch + 88 * l.side))
    (hWord : Fits w (DepthPass.wordLimit origin l.side))
    (hWeightFit : Fits w (weightBase + 122 * (l.side + 1)))
    (hBeforeGrid : gridBase + (GridJobs.jobs hd l.unit l.superWidth).length * GridIncidenceFields.stride ≤ scratch)
    (hRank : rankBase + letters ≤ out) (hRaw : raw + 24 * (l.side * l.side) ≤ origin)
    (hBeforeOrigin : out + (SelectorDepth.wordsAt hd l.unit l.superWidth raw routes origin rank j).length ≤ origin)
    (hAfterHeader : origin + 3 * l.side ≤ scratch)
    (hWeightGap : weightBase + 122 * (l.side + 1) ≤ out ∨ scratch + 88 * l.side ≤ weightBase)
    (hGrid : ∀ k : Fin (GridJobs.jobs hd l.unit l.superWidth).length,
      Block.HoldsList (gridBase + k.val * GridIncidenceFields.stride)
        ((GridHeaders.fields l ((GridJobs.jobs hd l.unit l.superWidth).get k)).map Prod.snd) x.mem)
    (hRankData : Block.HoldsList rankBase ((columnRanks rank).map Fin.val) x.mem)
    (hWeightData : ∀ s ∈ sparseStages, ∀ k ≤ tableHeight l.side l.unit s,
      x.mem (CacheSetup.weightBase l.side weightBase s + 2 * k) = unset s ^ k ∧
      x.mem (CacheSetup.weightBase l.side weightBase s + 2 * k + 1) =
        weight (11440 * l.unit) k (substripLimit s l.unit)) :
    let ws := SelectorDepth.wordsAt hd l.unit l.superWidth raw routes origin rank j
    let tc := termCount (gridSelection l.unit l.superWidth (activeDepths l.side l.active)) j
    let header := origin + 3 * j.val
    ∃ y, ExecWithin w code x y
        ((22292 + 22 * (83 * letters + 22) * letters + 9 * letters + 23) * (l.side + 1)) ∧
      y.regs selectorDest = out + ws.length ∧ Block.HoldsList out ws y.mem ∧
      Block.HoldsList header
        [DepthHeaderSetup.termBase origin l.side j.val, DepthHeaderSetup.selectorBase origin l.side j.val, tc] y.mem ∧
      ∀ a, (a < out ∨ out + ws.length ≤ a) → (a < header ∨ header + 3 ≤ a) →
        (a < scratch ∨ scratch + 88 * l.side ≤ a) → y.mem a = x.mem a := by
  intro ws tc header
  let xs := incidences hd l.unit l.superWidth j
  let n := xs.length
  let ranks := columnRanks rank
  let total := n * letters
  let q := SelectorCandidate.parameters l.side raw routes origin j.val 0 total
  let t := DepthHeaderSetup.termBase origin l.side j.val
  let s := DepthHeaderSetup.selectorBase origin l.side j.val
  let endInc := scratch + 4 * n
  have htc : total = tc := SelectorDepth.incidence_terms hd hW rank j
  have htotal : total ≤ depthCapacity l.side := by
    rw [htc]
    have hp := SelectorInit.terms_fit_capacity hu (activeDepths l.side l.active) j (W := l.superWidth)
    have hl : 0 < letters := by rw [letters_eq]; exact Fintype.card_pos
    exact (Nat.le_mul_of_pos_right tc hl).trans hp
  have hn : n ≤ 22 * l.side := by
    change (incidences hd l.unit l.superWidth j).length ≤ _
    rw [incidences_length, depthEntries_eq hd l.unit hW]
    exact gridAdjacent_length_le hu _ _
  have hnFit : Fits w (4 * n) := hScratch.of_le (by omega)
  have hNorm : (GridIncidenceScan.records hd l.unit l.superWidth j).length = 4 * n := by
    rw [GridIncidenceScan.records_length, ← incidences_length]
  have hheaderBound : header + 3 ≤ scratch := by
    have hj := j.isLt
    change origin + 3 * j.val + 3 ≤ scratch
    omega
  obtain ⟨hCache, ht, hs, hHdr, hCap⟩ := layout_bounds (origin := origin) j
  obtain ⟨a, ha, ⟨haD, haHold, haFrame⟩, haRegs⟩ := ExecWithin.rename_post (Fin.castAdd_injective 24 76)
    (GridIncidenceScan.exec l hd hu hW j (x.comap scanBank) hScan hScanIndex hScanOut
      hCoords hBeforeGrid hScratch hGrid)
  have haEnd : a.regs scanEnd = endInc := by
    change a.regs scanEnd = scratch + (GridIncidenceScan.records hd l.unit l.superWidth j).length at haD
    simpa only [hNorm] using haD
  let b := a.set headerEnd endInc
  have hb : ExecWithin w transferExtent a b 1 := by
    simpa only [transferExtent, haEnd, b] using
      (ExecWithin.copy (B := .standard) (w := w) (x := a) (d := headerEnd) (s := scanEnd))
  have hbExtent : b.regs headerEnd = endInc := Data.set_regs_self ..
  have hH : DepthHeaderSetup.Inputs (b.comap headerBank) origin l.side j.val scratch n :=
    header_inputs (x.comap headerBank) (b.comap headerBank) hHeader hbExtent (fun i hi =>
      (Data.set_regs_of_ne (fun he => hi (header_inj he)) _).trans
        (haRegs _ (fun k he => header_ne_scan i k he.symm)))
  obtain ⟨c, hc, ⟨hcTerms, hcT, hcS, hcHold, hcFrame⟩, hcRegs⟩ :=
    ExecWithin.rename_post header_inj
      (DepthHeaderSetup.exec (b.comap headerBank) hH hnFit (hWord.of_le (htotal.trans hCap))
        (hWord.of_le ht) (hWord.of_le hs) (hWord.of_le hHdr))
  have hcEnd : c.regs scanEnd = endInc :=
    (hcRegs _ (fun i => header_ne_scan i GridIncidenceScan.dest)).trans
      ((Data.set_regs_of_ne (header_ne_scan DepthHeaderSetup.incEnd GridIncidenceScan.dest).symm _).trans haEnd)
  let e := (((c.set selectEnd endInc).set termCountReg total).set termBaseReg t).set selectorBaseReg s
  have he : ExecWithin w transferHeader c e 4 := by
    have h0 : c.regs headerCount = total := hcTerms
    have h1 : c.regs headerTerm = t := hcT
    have h2 : c.regs headerSelector = s := hcS
    ram_eval [transferHeader, e, hcEnd, h0, h1, h2]
  have hSelFrame (i : Fin 58) : (c.comap selectBank).regs i = (x.comap selectBank).regs i := by
    exact (hcRegs _ (fun k => (select_ne_header i k).symm)).trans
      ((Data.set_regs_of_ne (select_ne_header i DepthHeaderSetup.incEnd) _).trans
        (haRegs _ (fun k => (select_ne_scan i k).symm)))
  have heSelect : e.comap selectBank = selectFields (c.comap selectBank) endInc total t s := by
    unfold e selectFields
    simp only [Data.comap_set (Fin.natAdd_injective 58 42)]
  have hEInputs : SelectorDepth.Inputs (e.comap selectBank) q xs ranks scratch rankBase weightBase := by
    apply select_inputs hSelect
    rw [heSelect]
    have hEq : (c.comap selectBank).regs = (x.comap selectBank).regs := funext hSelFrame
    simp only [selectFields, Data.set_regs, hEq]
    rfl
  have hEStart : (e.comap selectBank).regs SelectorDepth.idx = 0 := by
    rw [heSelect]
    exact (Data.set_regs_of_ne (by decide) _).trans ((Data.set_regs_of_ne (by decide) _).trans
      ((Data.set_regs_of_ne (by decide) _).trans ((Data.set_regs_of_ne (by decide) _).trans
        ((hSelFrame _).trans hSelectIndex))))
  have hEDest : (e.comap selectBank).regs SelectorDepth.dest = out := by
    rw [heSelect]
    exact (Data.set_regs_of_ne (by decide) _).trans ((Data.set_regs_of_ne (by decide) _).trans
      ((Data.set_regs_of_ne (by decide) _).trans ((Data.set_regs_of_ne (by decide) _).trans
        ((hSelFrame _).trans hOut))))
  have hSep : out + ws.length ≤ header := hBeforeOrigin.trans (Nat.le_add_right ..)
  have hFrame (loc : ℕ) (hh : loc < header ∨ header + 3 ≤ loc)
      (hs : loc < scratch ∨ scratch + 88 * l.side ≤ loc) : e.mem loc = x.mem loc := by
    have haF : a.mem loc = x.mem loc := haFrame loc (hs.imp_right (fun h => by
      rw [hNorm]
      omega))
    exact (hcFrame loc hh).trans haF
  have hRows : Block.HoldsList scratch (xs.flatMap Incidence.words) e.mem := by
    have hA : Block.HoldsList scratch (xs.flatMap Incidence.words) a.mem := by
      rw [incidences_words]
      exact haHold
    apply hA.frame
    intro loc hge _
    exact hcFrame loc (.inr (hheaderBound.trans hge))
  have hN : ranks.length = letters := SelectorCandidate.columnRanks_length rank
  have hRanks : Block.HoldsList rankBase (ranks.map Fin.val) e.mem := by
    apply hRankData.frame
    intro loc _ hl
    rw [List.length_map, hN] at hl
    have h' := hl.trans_le hRank
    exact hFrame loc (.inl (h'.trans_le (by omega))) (.inl (h'.trans_le (by omega)))
  have hWeights' (v : Incidence l.side) (hv : v ∈ xs) (k : ℕ) (hk : k ≤ tableHeight l.side l.unit v.1.stage) :
      e.mem (CacheSetup.weightBase l.side weightBase v.1.stage + 2 * k) = unset v.1.stage ^ k ∧
      e.mem (CacheSetup.weightBase l.side weightBase v.1.stage + 2 * k + 1) =
        weight (11440 * l.unit) k (substripLimit v.1.stage l.unit) := by
    let i := v.1.stage
    let loc := CacheSetup.weightBase l.side weightBase i + 2 * k
    have hLower : weightBase ≤ loc := by unfold loc CacheSetup.weightBase; omega
    have hUpper : loc + 1 < weightBase + 122 * (l.side + 1) := by
      have hb := Nat.mul_le_mul_right (2 * (l.side + 1)) i.isLt
      rw [Nat.succ_mul, show 61 * (2 * (l.side + 1)) = 122 * (l.side + 1) by ring] at hb
      have hk' : k ≤ l.side := hk.trans (min_le_left ..)
      unfold loc CacheSetup.weightBase
      omega
    have heq (a : ℕ) (hl : weightBase ≤ a) (hh : a < weightBase + 122 * (l.side + 1)) :
        e.mem a = x.mem a := by
      rcases hWeightGap with h | h
      · have hl := hh.trans_le h
        exact hFrame a (.inl (hl.trans_le (by omega))) (.inl (hl.trans_le (by omega)))
      · exact hFrame a (.inr (by omega)) (.inr (h.trans hl))
    change e.mem loc = _ ∧ e.mem (loc + 1) = _
    rw [heq _ hLower (by omega), heq _ (by omega) hUpper]
    exact hWeightData v.1.stage (incidence_sparse hv) k hk
  have hCaps (i : ℕ) (hi : i < letters) (k : Fin xs.length) (r : Fin ranks.length) :
      SelectorHeaderWriter.Space w (SelectorRanks.update
        (SelectorCandidate.atIncidence (SelectorDepth.parameters q i) l.unit (xs.get k) k.val)
        r.val (ranks.get r).val) := by
    let p := SelectorRanks.update
      (SelectorCandidate.atIncidence (SelectorDepth.parameters q i) l.unit (xs.get k) k.val)
      r.val (ranks.get r).val
    change SelectorHeaderWriter.Space w p
    have hv := mem_incidences (show xs.get k ∈ xs from List.get_mem ..)
    have hgt := block_height_pos hv.1
    have hb := (xs.get k).1.interval.fit
    have hr : r.val < letters := r.isLt.trans_le hN.le
    have hoffset : p.offset < total := by
      change 0 + k.val * letters + r.val < n * letters
      have hmul := Nat.mul_le_mul_right letters k.isLt
      rw [Nat.succ_mul] at hmul
      change k.val * letters + letters ≤ n * letters at hmul
      omega
    have hcap : total * letters ≤ depthCapacity l.side := by
      rw [htc]
      exact SelectorInit.terms_fit_capacity hu (activeDepths l.side l.active) j (W := l.superWidth)
    exact SelectorHeaderWriter.space_of_layout p j.isLt (xs.get k).2.isLt (show p.first < p.m by
      change (xs.get k).1.interval.first < l.side
      omega) hi (ranks.get r).isLt hoffset hcap hRaw hWord
  have hSpaceOut : out + ws.length ≤ scratch := hSep.trans ((Nat.le_add_right header 3).trans hheaderBound)
  have hDeep : ∃ z, ExecWithin w SelectorDepth.code (e.comap selectBank) z
      (((83 * letters + 22) * n + 9) * letters + 2) ∧
      z.regs SelectorDepth.dest = out + ws.length ∧ Block.HoldsList out ws z.mem ∧
        ∀ a, a < out ∨ out + ws.length ≤ a → z.mem a = e.mem a := by
    obtain ⟨z, _, hz, _, _, hD, hHold, hSafe⟩ := SelectorDepth.exec q xs ranks (e.comap selectBank)
      hN hEInputs hEStart hEDest (Nat.zero_lt_of_lt j.isLt) (by rwa [hN])
      (hScratch.of_le (hSpaceOut.trans (Nat.le_add_right ..)))
      (hScratch.of_le (by
        change scratch + n * 4 ≤ scratch + 88 * l.side
        omega))
      (hWord.of_le (htotal.trans hCap))
      (hWord.of_le ((Nat.le_add_left .. : letters ≤ cacheStart origin l.side).trans hCache))
      (.inr hSpaceOut)
      (hWeightGap.imp id (fun h => hSpaceOut.trans ((Nat.le_add_right ..).trans h)))
      hRanks hRows hWeightFit hWeights'
      (fun v hv => ⟨block_height_pos (mem_incidences hv).1, incidence_height_le hv⟩) hCaps
    exact ⟨z, hz, hD, hHold, hSafe⟩
  obtain ⟨y, hy, ⟨hyEnd, hyHold, hyFrame⟩, _⟩ := ExecWithin.rename_post (Fin.natAdd_injective 58 42) hDeep
  have hHeaderHold : Block.HoldsList header [t, s, total] c.mem := hcHold
  have hHeaderY : Block.HoldsList header [t, s, tc] y.mem := by
    rw [← htc]
    apply hHeaderHold.frame
    intro loc hloc _
    exact hyFrame loc (.inr (hSep.trans hloc))
  refine ⟨y, (ha.seq (hb.seq (hc.seq (he.seq hy)))).mono ?_, hyEnd, hyHold, hHeaderY,
    fun loc ho hh hi => (hyFrame loc ho).trans (hFrame loc hh hi)⟩
  have hn' := Nat.mul_le_mul_left (83 * letters + 22) hn
  have hn'' := Nat.mul_le_mul_right letters hn'
  have hTime : ((83 * letters + 22) * n + 9) * letters ≤
      (22 * (83 * letters + 22) * letters) * l.side + 9 * letters := by
    rw [Nat.add_mul, show (22 * (83 * letters + 22) * letters) * l.side =
      (83 * letters + 22) * (22 * l.side) * letters by ring]
    exact Nat.add_le_add_right hn'' _
  calc
    _ ≤ 22292 * (l.side + 1) + (22 * (83 * letters + 22) * letters) * l.side + 9 * letters + 23 := by
      omega
    _ ≤ 22292 * (l.side + 1) + (22 * (83 * letters + 22) * letters) * (l.side + 1) +
        (9 * letters + 23) * (l.side + 1) := by
      rw [Nat.add_assoc (22292 * (l.side + 1) + _) (9 * letters) 23]
      have h₁ : (22 * (83 * letters + 22) * letters) * l.side ≤
          (22 * (83 * letters + 22) * letters) * (l.side + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have h₂ := Nat.le_mul_of_pos_right (9 * letters + 23) (Nat.succ_pos l.side)
      exact Nat.add_le_add (Nat.add_le_add le_rfl h₁) h₂
    _ = _ := by ring

end Rubik.Cube.Slotnet61.SelectorWorker
