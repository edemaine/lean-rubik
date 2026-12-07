module

public import Rubik.Slotnet61LookaheadSelectorWorker
public import Rubik.Slotnet61SelectorTemplate
import all Rubik.Slotnet61SelectorTemplate
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! The frozen registers for the lookahead descriptor generator. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.SelectorWorker

open Cslib.WordRAM GeometryEnumeration IntegerScores
open Slotnet61.SelectorWorker (scanBank headerBank selectBank scanTemplate headerTemplateOf
  selectTemplateOf prepared prepared_scan prepared_header prepared_select local_scan scanEnd
  selectorDest selectFields)
open SelectorLayout

def headerTemplate (m origin scratch : ℕ) : Fin 18 → ℕ :=
  headerTemplateOf scratch letters (4 * depthCapacity m) (2 * depthCapacity m)
    (termStart origin m) (DepthPass.selectorStart origin m) origin

def selectTemplateFor (m raw routes origin scratch rankBase weightBase onValue offValue unsetValue : ℕ)
    (r : Fin 58) : ℕ :=
  if r.val = 10 then offValue else if r.val = 23 then unsetValue else
    selectTemplateOf m raw routes origin scratch rankBase weightBase onValue r

def selectTemplate (m raw routes origin scratch rankBase weightBase : ℕ) : Fin 58 → ℕ :=
  selectTemplateFor m raw routes origin scratch rankBase weightBase Scores.on Scores.den (Scores.unset 0)

def template (l : GridStep.Layout) (origin raw routes grid jobs scratch rankBase weightBase : ℕ) : Fin 100 → ℕ :=
  Fin.append (Fin.append (scanTemplate l grid jobs scratch) (headerTemplate l.side origin scratch))
    (selectTemplate l.side raw routes origin scratch rankBase weightBase)

private theorem header_incBase (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.incBase = scratch := rfl

private theorem header_incEnd (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.incEnd = scratch + 4 * 0 := rfl

private theorem header_letterCount (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.letterCount = letters := rfl

private theorem header_depth (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.depth = j := rfl

private theorem header_termWords_of (scratch alphabet termStride selectorStride terms selectors origin j : ℕ)
    (mem : ℕ → ℕ) :
    let x := (⟨headerTemplateOf scratch alphabet termStride selectorStride terms selectors origin, mem⟩ :
      Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.termWords = termStride := rfl

private theorem header_termWords (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.termWords = 4 * depthCapacity m := header_termWords_of ..

private theorem header_selectorWords_of (scratch alphabet termStride selectorStride terms selectors origin j : ℕ)
    (mem : ℕ → ℕ) :
    let x := (⟨headerTemplateOf scratch alphabet termStride selectorStride terms selectors origin, mem⟩ :
      Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.selectorWords = selectorStride := rfl

private theorem header_selectorWords (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.selectorWords = 2 * depthCapacity m := header_selectorWords_of ..

private theorem header_terms (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.terms = termStart origin m := rfl

private theorem header_selectors (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.selectors = DepthPass.selectorStart origin m := rfl

private theorem header_originReg (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.originReg = origin := rfl

private theorem header_one (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.one = 1 := rfl

private theorem header_three (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.three = 3 := rfl

private theorem header_four (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    x.regs DepthHeaderSetup.four = 4 := rfl

private theorem local_header (m origin scratch j : ℕ) (mem : ℕ → ℕ) :
    let x := (⟨headerTemplate m origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j
    DepthHeaderSetup.InputsFor x (depthCapacity m) origin m j scratch 0 :=
  ⟨header_incBase m origin scratch j mem,
    header_incEnd m origin scratch j mem,
    header_letterCount m origin scratch j mem,
    header_depth m origin scratch j mem,
    header_termWords m origin scratch j mem,
    header_selectorWords m origin scratch j mem,
    header_terms m origin scratch j mem,
    header_selectors m origin scratch j mem,
    header_originReg m origin scratch j mem,
    header_one m origin scratch j mem,
    header_three m origin scratch j mem,
    header_four m origin scratch j mem⟩

private def localSelectorFor (m raw routes origin scratch rankBase weightBase j out n onValue offValue unsetValue : ℕ)
    (mem : ℕ → ℕ) : Data 58 :=
  let a := ((⟨selectTemplateFor m raw routes origin scratch rankBase weightBase onValue offValue unsetValue, mem⟩ : Data 58).set
    (SelectorDepth.sel SelectorHeaderWriter.depth) j).set SelectorDepth.dest out
  selectFields a (scratch + 4 * n) (n * letters)
    (DepthHeaderSetup.termBaseFor (depthCapacity m) origin m j)
    (DepthHeaderSetup.selectorBaseFor (depthCapacity m) origin m j)

private def localSelector (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) : Data 58 :=
  localSelectorFor m raw routes origin scratch rankBase weightBase j out n Scores.on Scores.den (Scores.unset 0) mem

private theorem select_zero (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.zero) = 0 := rfl

private theorem select_one (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.one) = 1 := rfl

private theorem select_two (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.two) = 2 := rfl

private theorem select_four (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.four) = 4 := rfl

private theorem select_six (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.six) = 6 := rfl

private theorem select_colors (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.colors) = 24 := rfl

private theorem select_alphabet (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.alphabet) = letters := rfl

private theorem select_orbits (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.orbits) = 6 ^ 24 := rfl

private theorem select_onWord_for
    (m raw routes origin scratch rankBase weightBase j out n a b c : ℕ) (mem : ℕ → ℕ) :
    (localSelectorFor m raw routes origin scratch rankBase weightBase j out n a b c mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.onWord) = a := rfl

private theorem select_onWord (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.onWord) = Scores.on :=
  select_onWord_for ..

private theorem select_offWord_for
    (m raw routes origin scratch rankBase weightBase j out n a b c : ℕ) (mem : ℕ → ℕ) :
    (localSelectorFor m raw routes origin scratch rankBase weightBase j out n a b c mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.offWord) = b := rfl

private theorem select_offWord (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.offWord) = Scores.den :=
  select_offWord_for ..

private theorem select_side (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.side) = m := rfl

private theorem select_raw (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.raw) = raw := rfl

private theorem select_routes (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.routes) = routes := rfl

private theorem select_depth (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.depth) = j := rfl

private theorem select_candidate (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.candidate) = 0 := rfl

private theorem select_terms (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.terms) = n * letters := rfl

private theorem select_offset (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.offset) = 0 := rfl

private theorem select_stage (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.stage) = 0 := rfl

private theorem select_first (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.first) = 0 := rfl

private theorem select_column (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.column) = 0 := rfl

private theorem select_columnRank (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.columnRank) = 0 := rfl

private theorem select_score (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.score) = 0 := rfl

private theorem select_unsetWord (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.unsetWord) = Scores.unset 0 := rfl

private theorem select_cacheBase (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.cacheBase) = DepthPass.cacheStart origin m := rfl

private theorem select_termBase (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.termBase) = DepthHeaderSetup.termBaseFor (depthCapacity m) origin m j := rfl

private theorem select_selectorBase (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.selectorBase) = DepthHeaderSetup.selectorBaseFor (depthCapacity m) origin m j := rfl

private theorem select_rankBase (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.rankBase) = origin + 3 * m := rfl

private theorem select_fixedBase (m raw routes origin scratch rankBase weightBase j out n : ℕ)
    (mem : ℕ → ℕ) :
    (localSelector m raw routes origin scratch rankBase weightBase j out n mem).regs
      (SelectorDepth.sel SelectorHeaderWriter.fixedBase) = origin + 4 * m := rfl

private theorem select_header_of_fields (x : Data 58) (p : SelectorHeaderWriter.Parameters)
    (h0 : x.regs (SelectorDepth.sel SelectorHeaderWriter.zero) = 0)
    (h1 : x.regs (SelectorDepth.sel SelectorHeaderWriter.one) = 1)
    (h2 : x.regs (SelectorDepth.sel SelectorHeaderWriter.two) = 2)
    (h3 : x.regs (SelectorDepth.sel SelectorHeaderWriter.four) = 4)
    (h4 : x.regs (SelectorDepth.sel SelectorHeaderWriter.six) = 6)
    (h5 : x.regs (SelectorDepth.sel SelectorHeaderWriter.colors) = 24)
    (h6 : x.regs (SelectorDepth.sel SelectorHeaderWriter.alphabet) = letters)
    (h7 : x.regs (SelectorDepth.sel SelectorHeaderWriter.orbits) = 6 ^ 24)
    (h8 : x.regs (SelectorDepth.sel SelectorHeaderWriter.onWord) = Scores.on)
    (h9 : x.regs (SelectorDepth.sel SelectorHeaderWriter.offWord) = Scores.den)
    (h10 : x.regs (SelectorDepth.sel SelectorHeaderWriter.side) = p.m)
    (h11 : x.regs (SelectorDepth.sel SelectorHeaderWriter.raw) = p.raw)
    (h12 : x.regs (SelectorDepth.sel SelectorHeaderWriter.routes) = p.table)
    (h13 : x.regs (SelectorDepth.sel SelectorHeaderWriter.depth) = p.depth)
    (h14 : x.regs (SelectorDepth.sel SelectorHeaderWriter.candidate) = p.candidate)
    (h15 : x.regs (SelectorDepth.sel SelectorHeaderWriter.terms) = p.terms)
    (h16 : x.regs (SelectorDepth.sel SelectorHeaderWriter.offset) = p.offset)
    (h17 : x.regs (SelectorDepth.sel SelectorHeaderWriter.stage) = p.stage.val)
    (h18 : x.regs (SelectorDepth.sel SelectorHeaderWriter.first) = p.first)
    (h19 : x.regs (SelectorDepth.sel SelectorHeaderWriter.column) = p.column)
    (h20 : x.regs (SelectorDepth.sel SelectorHeaderWriter.columnRank) = p.columnRank)
    (h21 : x.regs (SelectorDepth.sel SelectorHeaderWriter.score) = p.score)
    (h22 : x.regs (SelectorDepth.sel SelectorHeaderWriter.unsetWord) = Scores.unset p.stage)
    (h23 : x.regs (SelectorDepth.sel SelectorHeaderWriter.cacheBase) = DepthPass.cacheStart p.origin p.m)
    (h24 : x.regs (SelectorDepth.sel SelectorHeaderWriter.termBase) = p.termBaseFor config)
    (h25 : x.regs (SelectorDepth.sel SelectorHeaderWriter.selectorBase) = p.selectorBaseFor config)
    (h26 : x.regs (SelectorDepth.sel SelectorHeaderWriter.rankBase) = p.origin + 3 * p.m)
    (h27 : x.regs (SelectorDepth.sel SelectorHeaderWriter.fixedBase) = p.origin + 4 * p.m)
    : SelectorHeaderWriter.RegistersFor config (((x.comap SelectorDepth.bank).comap SelectorIncidence.rankBank).comap
      SelectorRanks.bank) p :=
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27⟩

private theorem local_select_header (m raw routes origin scratch rankBase weightBase j out n : ℕ) (mem : ℕ → ℕ) :
    let x := localSelector m raw routes origin scratch rankBase weightBase j out n mem
    let q := SelectorCandidate.parameters m raw routes origin j 0 (n * letters)
    SelectorHeaderWriter.RegistersFor config (((x.comap SelectorDepth.bank).comap SelectorIncidence.rankBank).comap
      SelectorRanks.bank) q := by
  intro x q
  apply select_header_of_fields x q
  · exact select_zero m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_one m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_two m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_four m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_six m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_colors m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_alphabet m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_orbits m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_onWord m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_offWord m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_side m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_raw m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_routes m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_depth m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_candidate m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_terms m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_offset m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_stage m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_first m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_column m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_columnRank m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_score m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_unsetWord m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_cacheBase m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_termBase m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_selectorBase m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_rankBase m raw routes origin scratch rankBase weightBase j out n mem
  · exact select_fixedBase m raw routes origin scratch rankBase weightBase j out n mem

private theorem local_select (m raw routes origin scratch rankBase weightBase j out : ℕ)
    (mem : ℕ → ℕ) (xs : List (Incidence m)) (rank : EvenWires ≃ Fin letters) :
    let x := localSelector m raw routes origin scratch rankBase weightBase j out xs.length mem
    let q := SelectorCandidate.parameters m raw routes origin j 0 (xs.length * letters)
    SelectorDepth.InputsFor config x q xs (columnRanks rank) scratch rankBase weightBase :=
  ⟨local_select_header m raw routes origin scratch rankBase weightBase j out xs.length mem,
    rfl, congrArg (scratch + ·) (Nat.mul_comm 4 xs.length), rfl, rfl, rfl, rfl,
    (SelectorCandidate.columnRanks_length rank).symm⟩

theorem prepared_regs (l : GridStep.Layout) (origin raw routes grid scratch rankBase weightBase out : ℕ)
    (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters) (j : Fin l.side) (mem : ℕ → ℕ) :
    let jobs := (GridJobs.jobsFor hd (fun i => blockWidth i l.unit) l.superWidth).length
    let x := prepared (template l origin raw routes grid jobs scratch rankBase weightBase) mem j.val out
    let xs := incidences hd l.unit l.superWidth j
    let total := xs.length * letters
    let q := SelectorCandidate.parameters l.side raw routes origin j.val 0 total
    GridIncidenceScan.Registers (x.comap scanBank) l j grid jobs ∧
      (x.comap scanBank).regs GridIncidenceScan.index = 0 ∧ x.regs scanEnd = scratch ∧
      DepthHeaderSetup.InputsFor (x.comap headerBank) (depthCapacity l.side) origin l.side j.val scratch 0 ∧
      (x.comap selectBank).regs SelectorDepth.idx = 0 ∧ x.regs selectorDest = out ∧
      SelectorDepth.InputsFor config
        (selectFields (x.comap selectBank) (scratch + 4 * xs.length) total
          (DepthHeaderSetup.termBaseFor (depthCapacity l.side) origin l.side j.val) (DepthHeaderSetup.selectorBaseFor (depthCapacity l.side) origin l.side j.val))
        q xs (columnRanks rank) scratch rankBase weightBase := by
  intro jobs x xs total q
  let regs := template l origin raw routes grid jobs scratch rankBase weightBase
  let init : Data 100 := ⟨regs, mem⟩
  have hSc : init.comap scanBank = ⟨scanTemplate l grid jobs scratch, mem⟩ := by
    refine Data.ext ?_ rfl
    funext i
    change Fin.append (Fin.append (scanTemplate l grid jobs scratch) (headerTemplate l.side origin scratch))
      (selectTemplate l.side raw routes origin scratch rankBase weightBase)
      (Fin.castAdd 58 (Fin.castAdd 18 i)) = _
    rw [Fin.append_left, Fin.append_left]
  have hH : init.comap headerBank = ⟨headerTemplate l.side origin scratch, mem⟩ := by
    refine Data.ext ?_ rfl
    funext i
    change Fin.append (Fin.append (scanTemplate l grid jobs scratch) (headerTemplate l.side origin scratch))
      (selectTemplate l.side raw routes origin scratch rankBase weightBase)
      (Fin.castAdd 58 (Fin.natAdd 24 i)) = _
    rw [Fin.append_left, Fin.append_right]
  have hSel : init.comap selectBank = ⟨selectTemplate l.side raw routes origin scratch rankBase weightBase, mem⟩ := by
    refine Data.ext ?_ rfl
    funext i
    change Fin.append (Fin.append (scanTemplate l grid jobs scratch) (headerTemplate l.side origin scratch))
      (selectTemplate l.side raw routes origin scratch rankBase weightBase) (Fin.natAdd 42 i) = _
    rw [Fin.append_right]
  have hscan : x.comap scanBank = (⟨scanTemplate l grid jobs scratch, mem⟩ : Data 24).set GridIncidenceScan.depth j.val := by
    dsimp only [x]
    rw [prepared_scan]
    change (init.comap scanBank).set GridIncidenceScan.depth j.val = _
    rw [hSc]
  have hheader : x.comap headerBank = (⟨headerTemplate l.side origin scratch, mem⟩ : Data 18).set DepthHeaderSetup.depth j.val := by
    dsimp only [x]
    rw [prepared_header]
    change (init.comap headerBank).set DepthHeaderSetup.depth j.val = _
    rw [hH]
  have hselect : x.comap selectBank = ((⟨selectTemplate l.side raw routes origin scratch rankBase weightBase, mem⟩ : Data 58).set (SelectorDepth.sel SelectorHeaderWriter.depth) j.val).set SelectorDepth.dest out := by
    dsimp only [x]
    rw [prepared_select]
    change ((init.comap selectBank).set (SelectorDepth.sel SelectorHeaderWriter.depth) j.val).set SelectorDepth.dest out = _
    rw [hSel]
  have hScan := local_scan l grid jobs scratch j mem
  have hHead := local_header l.side origin scratch j.val mem
  have hSe := local_select l.side raw routes origin scratch rankBase weightBase j.val out mem xs rank
  have hScanOut : x.regs scanEnd = scratch := by
    change (x.comap scanBank).regs GridIncidenceScan.dest = scratch
    rw [hscan]
    exact hScan.2.2
  have hOut : x.regs selectorDest = out := by
    change (x.comap selectBank).regs SelectorDepth.dest = out
    rw [hselect]
    exact Data.set_regs_self ..
  rw [hscan, hheader, hselect]
  exact ⟨hScan.1, hScan.2.1, hScanOut, hHead, rfl, hOut, hSe⟩

end Rubik.Cube.Slotnet61.Lookahead.SelectorWorker
