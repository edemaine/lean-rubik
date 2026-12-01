module

public import Rubik.Slotnet61SelectorTemplate
public import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Generate the complete selector and depth-header arrays. The program
reuses one linear-size incidence buffer throughout the depth loop. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SelectorSetup

open Cslib.WordRAM GeometryEnumeration IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters

abbrev bank (i : Fin 100) : Fin 204 := Fin.castAdd 104 i
def frozen (i : Fin 100) : Fin 204 := Fin.castAdd 4 (Fin.natAdd 100 i)
abbrev cursor : Fin 204 := 200
abbrev stop : Fin 204 := 201
abbrev dest : Fin 204 := 202
abbrev one : Fin 204 := 203
abbrev scanDepth := bank SelectorWorker.scanDepth
abbrev headerDepth := bank SelectorWorker.headerDepth
abbrev selectorDepth := bank SelectorWorker.selectorDepth
abbrev outReg := bank SelectorWorker.selectorDest

def startDepth : Code .standard 204 := ram[
  scanDepth ← cursor;
  headerDepth ← cursor;
  selectorDepth ← cursor;
  outReg ← dest ]

def prepare : Code .standard 204 := .seq (copyBank frozen bank one) startDepth

def advance : Code .standard 204 := ram[dest ← outReg; cursor ← cursor + one]

def step : Code .standard 204 := .seq prepare (.seq (SelectorWorker.code.rename bank) advance)

def code : Code .standard 204 := .loop (.lt cursor stop) step

def timeCoeff : ℕ := 19457 + 16 * (83 * letters + 22) * letters + 9 * letters + 134

noncomputable def words {m d : ℕ} (hd : d ≤ m) (u W raw routes origin : ℕ) (rank : EvenWires ≃ Fin letters) : List ℕ :=
  (List.finRange m).flatMap (SelectorDepth.wordsAt hd u W raw routes origin rank)

private theorem frozen_large (i : Fin 100) : 100 ≤ (frozen i).val := by change 100 ≤ 100 + i.val; omega

private theorem bank_small (i : Fin 100) : (bank i).val < 100 := i.isLt

private theorem bank_ne_large (i : Fin 100) {j : Fin 204} (hj : 100 ≤ j.val) : bank i ≠ j := by
  intro h
  have hh := congrArg Fin.val h
  have hi := bank_small i
  omega

private theorem prepare_exec {w : ℕ} (x : Data 204) :
    ∃ y, ExecWithin w prepare x y 105 ∧
      y.comap bank = SelectorWorker.prepared (x.regs ∘ frozen) x.mem (x.regs cursor) (x.regs dest) ∧
      ∀ r : Fin 204, 100 ≤ r.val → y.regs r = x.regs r := by
  obtain ⟨a, ha, ham, hav, haf⟩ := copyBank_exec (B := .standard) frozen bank one
    (Fin.castAdd_injective 100 104) (fun i j => (bank_ne_large j (frozen_large i)).symm) w x
  have hj := haf cursor (fun i => bank_ne_large i (by decide))
  have hp := haf dest (fun i => bank_ne_large i (by decide))
  let j := x.regs cursor
  let p := x.regs dest
  let y := (((a.set scanDepth j).set headerDepth j).set selectorDepth j).set outReg p
  have hy : ExecWithin w startDepth a y 4 := by
    ram_eval [startDepth, y, j, p, hj, hp]
  refine ⟨y, ha.seq hy, ?_, ?_⟩
  · have he : a.comap bank = ⟨x.regs ∘ frozen, x.mem⟩ := Data.ext (funext hav) ham
    simp only [y, Data.comap_set (Fin.castAdd_injective 100 104), he, SelectorWorker.prepared, j, p]
  · intro r hr
    have hn (q : Fin 100) : r ≠ bank q := (bank_ne_large q hr).symm
    exact (Data.set_regs_of_ne (hn _) _).trans ((Data.set_regs_of_ne (hn _) _).trans
      ((Data.set_regs_of_ne (hn _) _).trans ((Data.set_regs_of_ne (hn _) _).trans
        (haf _ (fun q => (hn q).symm)))))

private theorem advance_exec {w j out : ℕ} (x : Data 204) (hj : x.regs cursor = j)
    (hd : x.regs outReg = out) (h₁ : x.regs one = 1) (hf : Fits w (j + 1)) :
    ExecWithin w advance x ((x.set dest out).set cursor (j + 1)) 2 := by
  ram_eval [advance, hj, hd, h₁, hf]

noncomputable def depthHeader (l : GridStep.Layout) (origin : ℕ) (j : Fin l.side) : List ℕ :=
  [DepthHeaderSetup.termBase origin l.side j.val, DepthHeaderSetup.selectorBase origin l.side j.val,
    termCount (gridSelection l.unit l.superWidth (activeDepths l.side l.active)) j]

set_option maxHeartbeats 3500000 in
/-- The complete native selector generator takes quadratic time. Its scalar
layout parameters include the size of the generated grid header array. -/
theorem exec {w origin raw routes gridBase scratch rankBase weightBase out : ℕ}
    (l : GridStep.Layout) (hd : l.active ≤ l.side) (hu : 0 < l.unit) (hW : 0 < l.superWidth)
    (rank : EvenWires ≃ Fin letters) (x : Data 204)
    (hTemplate : x.regs ∘ frozen = SelectorWorker.template l origin raw routes gridBase
      (GridJobs.jobs hd l.unit l.superWidth).length scratch rankBase weightBase)
    (hStart : x.regs cursor = 0) (hStop : x.regs stop = l.side)
    (hOut : x.regs dest = out) (hOne : x.regs one = 1)
    (hCoords : Fits w (l.side + l.superWidth)) (hScratch : Fits w (scratch + 64 * l.side))
    (hWord : Fits w (DepthPass.wordLimit origin l.side))
    (hWeightFit : Fits w (weightBase + 122 * (l.side + 1)))
    (hBeforeGrid : out + (words hd l.unit l.superWidth raw routes origin rank).length ≤ gridBase)
    (hAfterGrid : gridBase + (GridJobs.jobs hd l.unit l.superWidth).length * GridIncidenceFields.stride ≤ origin)
    (hRank : rankBase + letters ≤ out) (hRaw : raw + 24 * (l.side * l.side) ≤ origin)
    (hAfterHeader : origin + 3 * l.side ≤ scratch)
    (hWeightGap : weightBase + 122 * (l.side + 1) ≤ out ∨ scratch + 64 * l.side ≤ weightBase)
    (hGrid : ∀ k : Fin (GridJobs.jobs hd l.unit l.superWidth).length,
      Block.HoldsList (gridBase + k.val * GridIncidenceFields.stride)
        ((GridHeaders.fields l ((GridJobs.jobs hd l.unit l.superWidth).get k)).map Prod.snd) x.mem)
    (hRankData : Block.HoldsList rankBase ((columnRanks rank).map Fin.val) x.mem)
    (hWeightData : ∀ s ∈ sparseStages, ∀ k ≤ tableHeight l.side l.unit s,
      x.mem (CacheSetup.weightBase l.side weightBase s + 2 * k) = unset s ^ k ∧
      x.mem (CacheSetup.weightBase l.side weightBase s + 2 * k + 1) =
        weight (11440 * l.unit) k (substripLimit s l.unit)) :
    let ws := words hd l.unit l.superWidth raw routes origin rank
    ∃ y, ExecWithin w code x y (timeCoeff * (l.side + 1) ^ 2) ∧
      y.regs dest = out + ws.length ∧ Block.HoldsList out ws y.mem ∧
      (∀ j : Fin l.side, Block.HoldsList (origin + 3 * j.val) (depthHeader l origin j) y.mem) ∧
      ∀ a, (a < out ∨ out + ws.length ≤ a) → (a < origin ∨ origin + 3 * l.side ≤ a) →
        (a < scratch ∨ scratch + 64 * l.side ≤ a) → y.mem a = x.mem a := by
  intro ws
  let T := 19457 + 16 * (83 * letters + 22) * letters + 9 * letters + 23
  let jobs := GridJobs.jobs hd l.unit l.superWidth
  let vals := SelectorWorker.template l origin raw routes gridBase jobs.length scratch rankBase weightBase
  let row := SelectorDepth.wordsAt hd l.unit l.superWidth raw routes origin rank
  let written (k : ℕ) := ((List.finRange l.side).take k).flatMap row
  let safe (a : ℕ) := (a < out ∨ out + ws.length ≤ a) ∧
    (a < origin ∨ origin + 3 * l.side ≤ a) ∧ (a < scratch ∨ scratch + 64 * l.side ≤ a)
  let P (k : ℕ) (y : Data 204) :=
    y.regs ∘ frozen = vals ∧ y.regs stop = l.side ∧ y.regs one = 1 ∧
    y.regs dest = out + (written k).length ∧ Block.HoldsList out (written k) y.mem ∧
    (∀ j : Fin l.side, j.val < k → Block.HoldsList (origin + 3 * j.val) (depthHeader l origin j) y.mem) ∧
    ∀ a, safe a → y.mem a = x.mem a
  have hp (k : ℕ) (hk : k < l.side) : written (k + 1) = written k ++ row ⟨k, hk⟩ := by
    have hk' : k < (List.finRange l.side).length := by rwa [List.length_finRange]
    simp only [written, List.take_succ_eq_append_getElem hk', List.flatMap_append, List.flatMap_singleton,
      List.getElem_finRange]
    rfl
  have hws : written l.side = ws := by
    have ht : (List.finRange l.side).take l.side = List.finRange l.side :=
      List.take_of_length_le (by simp)
    change ((List.finRange l.side).take l.side).flatMap row = ws
    rw [ht]
    rfl
  have hall (k : ℕ) : (written k).length ≤ ws.length :=
    ((List.take_sublist _ _).flatMap _).length_le
  have hLower : out + ws.length ≤ origin := hBeforeGrid.trans ((Nat.le_add_right ..).trans hAfterGrid)
  have hScratch' : origin ≤ scratch := (Nat.le_add_right ..).trans hAfterHeader
  have hP : P (x.regs cursor) x := by
    rw [hStart]
    exact ⟨hTemplate, hStop, hOne, by simpa only [written, List.take_zero, List.flatMap_nil, List.length_nil,
      Nat.add_zero] using hOut, Block.holdsList_nil out x.mem, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  have hStep (y : Data 204) (hy : P (y.regs cursor) y) (hk : y.regs cursor < l.side) :
      ∃ z, ExecWithin w step y z (T * (l.side + 1) + 107) ∧
        P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    let k := y.regs cursor
    let j : Fin l.side := ⟨k, hk⟩
    let p := y.regs dest
    let dhead := origin + 3 * k
    obtain ⟨hyT, hyN, hyOne, hyD, hyHold, hyHeads, hyMem⟩ := hy
    have hP' : p = out + (written k).length := hyD
    have hAdd : written (k + 1) = written k ++ row j := hp k hk
    have hBound : p + (row j).length ≤ out + ws.length := by
      rw [hP', Nat.add_assoc, ← List.length_append, ← hAdd]
      exact Nat.add_le_add_left (hall _) _
    obtain ⟨b, hb, hbState, hbRegs⟩ := prepare_exec (w := w) y
    rw [hyT] at hbState
    obtain ⟨hg, hgi, hgo, hh, hsi, hso, hp'⟩ :=
      SelectorWorker.prepared_regs l origin raw routes gridBase scratch rankBase weightBase p hd rank j y.mem
    rw [← hbState] at hg hgi hgo hh hsi hso hp'
    have hbMem : b.mem = y.mem :=
      show (b.comap bank).mem = (SelectorWorker.prepared vals y.mem k p).mem from congrArg Data.mem hbState
    have hG (i : Fin jobs.length) :
        Block.HoldsList (gridBase + i.val * GridIncidenceFields.stride)
          ((GridHeaders.fields l (jobs.get i)).map Prod.snd) b.mem := by
      apply (hGrid i).frame
      intro loc hlo hhi
      rw [hbMem]
      apply hyMem
      have hl : ((GridHeaders.fields l (jobs.get i)).map Prod.snd).length = GridIncidenceFields.stride := by
        simp only [GridHeaders.fields, List.length_map, GridIncidenceFields.stride]
      rw [hl, Nat.add_assoc, ← Nat.succ_mul] at hhi
      have hle := Nat.mul_le_mul_right GridIncidenceFields.stride i.isLt
      have hh : loc < origin := hhi.trans_le ((Nat.add_le_add_left hle _).trans hAfterGrid)
      exact ⟨.inr (hBeforeGrid.trans ((Nat.le_add_right ..).trans hlo)), .inl hh, .inl (hh.trans_le hScratch')⟩
    have hR : Block.HoldsList rankBase ((columnRanks rank).map Fin.val) b.mem := by
      apply hRankData.frame
      intro loc _ hhi
      rw [List.length_map, SelectorCandidate.columnRanks_length] at hhi
      have h' : loc < out := hhi.trans_le hRank
      have hd' : loc < origin := h'.trans_le ((Nat.le_add_right ..).trans hLower)
      rw [hbMem]
      exact hyMem loc ⟨.inl h', .inl hd', .inl (hd'.trans_le hScratch')⟩
    have hWeights (s : Fin 61) (hs : s ∈ sparseStages) (k : ℕ) (h : k ≤ tableHeight l.side l.unit s) :
        b.mem (CacheSetup.weightBase l.side weightBase s + 2 * k) = unset s ^ k ∧
        b.mem (CacheSetup.weightBase l.side weightBase s + 2 * k + 1) =
          weight (11440 * l.unit) k (substripLimit s l.unit) := by
      let addr := CacheSetup.weightBase l.side weightBase s + 2 * k
      have hl : weightBase ≤ addr := by unfold addr CacheSetup.weightBase; omega
      have hu' : addr + 1 < weightBase + 122 * (l.side + 1) := by
        have hm := Nat.mul_le_mul_right (2 * (l.side + 1)) s.isLt
        rw [Nat.succ_mul, show 61 * (2 * (l.side + 1)) = 122 * (l.side + 1) by ring] at hm
        have hk' : k ≤ l.side := h.trans (min_le_left ..)
        unfold addr CacheSetup.weightBase
        omega
      have hSafe (loc : ℕ) (h₁ : weightBase ≤ loc) (h₂ : loc < weightBase + 122 * (l.side + 1)) :
          safe loc := by
        rcases hWeightGap with h | h
        · have hb := h₂.trans_le h
          have hc := hb.trans_le ((Nat.le_add_right ..).trans hLower)
          exact ⟨.inl hb, .inl hc, .inl (hc.trans_le hScratch')⟩
        · have hb := h.trans h₁
          have hc := (Nat.le_add_right .. : scratch ≤ scratch + 64 * l.side).trans hb
          exact ⟨.inr (hLower.trans (hScratch'.trans hc)), .inr (hAfterHeader.trans hc), .inr hb⟩
      change b.mem addr = _ ∧ b.mem (addr + 1) = _
      rw [hbMem, hyMem _ (hSafe _ hl (by omega)), hyMem _ (hSafe _ (by omega) hu')]
      exact hWeightData s hs k h
    obtain ⟨c, hc, ⟨hcDest, hcHold, hcHeader, hcFrame⟩, hcRegs⟩ :=
      ExecWithin.rename_post (Fin.castAdd_injective 100 104)
        (SelectorWorker.exec l hd hu hW rank j (b.comap bank) hg hgi hgo hh hsi hso hp'
          hCoords hScratch hWord hWeightFit (hAfterGrid.trans hScratch')
          (hRank.trans (by rw [hP']; exact Nat.le_add_right ..)) hRaw (hBound.trans hLower) hAfterHeader
          (hWeightGap.imp (fun h => h.trans (by rw [hP']; exact Nat.le_add_right ..)) id)
          hG hR hWeights)
    have hKeep (r : Fin 204) (hr : 100 ≤ r.val) : c.regs r = y.regs r :=
      (hcRegs r (fun i => bank_ne_large i hr)).trans (hbRegs _ hr)
    let z := (c.set dest (p + (row j).length)).set cursor (k + 1)
    have hhi := hScratch.of_le (show k + 1 ≤ scratch + 64 * l.side by
      have hk' : k < l.side := hk
      omega)
    have hA : ExecWithin w advance c z 2 := advance_exec c (hKeep _ (by decide)) hcDest
      ((hKeep _ (by decide)).trans hyOne) hhi
    have hzF (r : Fin 204) (hr : 100 ≤ r.val) (h₁ : r ≠ cursor) (h₂ : r ≠ dest) : z.regs r = y.regs r :=
      (Data.set_regs_of_ne h₁ _).trans ((Data.set_regs_of_ne h₂ _).trans (hKeep _ hr))
    have hZtemplate : z.regs ∘ frozen = vals := by
      rw [← hyT]
      funext r
      exact hzF (frozen r) (frozen_large r)
        (fun h => by have he := congrArg Fin.val h; have hr := r.isLt; change 100 + r.val = 200 at he; omega)
        (fun h => by have he := congrArg Fin.val h; have hr := r.isLt; change 100 + r.val = 202 at he; omega)
    have hd' : z.regs dest = out + (written (k + 1)).length := by
      have hD : z.regs dest = p + (row j).length :=
        (Data.set_regs_of_ne (by decide) _).trans (Data.set_regs_self ..)
      rw [hD, hP', hAdd, List.length_append, Nat.add_assoc]
    have hLocalFrame (loc : ℕ) (h₁ : loc < p ∨ p + (row j).length ≤ loc)
        (h₂ : loc < dhead ∨ dhead + 3 ≤ loc) (h₃ : loc < scratch ∨ scratch + 64 * l.side ≤ loc) :
        z.mem loc = y.mem loc := (hcFrame loc h₁ h₂ h₃).trans (congrFun hbMem loc)
    have hHold' : Block.HoldsList out (written (k + 1)) z.mem := by
      rw [hAdd]
      have hPrefix := hyHold.frame (fun loc _ h => hLocalFrame loc
        (.inl (h.trans_le hP'.symm.le)) (.inl (h.trans_le (by omega))) (.inl (h.trans_le (by omega))))
      exact hPrefix.append (hP' ▸ hcHold)
    have hHeads' (i : Fin l.side) (hi : i.val < k + 1) :
        Block.HoldsList (origin + 3 * i.val) (depthHeader l origin i) z.mem := by
      by_cases h : i.val = k
      · have he : i = j := Fin.ext h
        exact he.symm ▸ hcHeader
      · have hilt : i.val < k := by omega
        apply (hyHeads i hilt).frame
        intro loc _ hi'
        have hEnd : loc < origin + 3 * i.val + 3 := hi'
        have hPrev : loc < dhead := by unfold dhead; omega
        exact hLocalFrame loc (.inr (hBound.trans (hLower.trans (by omega)))) (.inl hPrev)
          (.inl (hPrev.trans_le (by have := j.isLt; unfold dhead; omega)))
    have hFinal (a : ℕ) (h : safe a) : z.mem a = x.mem a :=
      (hLocalFrame a (h.1.imp (fun h => h.trans_le (by rw [hP']; exact Nat.le_add_right ..)) (hBound.trans ·))
        (h.2.1.imp (fun h => h.trans_le (Nat.le_add_right ..)) (fun h => by
          have hk' : k < l.side := hk
          unfold dhead
          omega)) h.2.2).trans (hyMem a h)
    have hRun : ExecWithin w (SelectorWorker.code.rename bank) b c (T * (l.side + 1)) := hc
    exact ⟨z, (hb.seq (hRun.seq hA)).mono (by omega),
      ⟨hZtemplate, (hzF _ (by decide) (by decide) (by decide)).trans hyN,
        (hzF _ (by decide) (by decide) (by decide)).trans hyOne, hd', hHold', hHeads', hFinal⟩,
      Data.set_regs_self ..⟩
  obtain ⟨y, hy, ⟨_, _, _, hyd, hym, hhy, hyf⟩, _⟩ :=
    ExecWithin.loop_count P (fun _ h => h.2.1) hStep
      (by rw [hStart]; exact Nat.zero_le _) hP
  rw [hws] at hyd hym
  have hTime : (l.side - x.regs cursor) * (T * (l.side + 1) + 107 + 2) + 2 ≤
      timeCoeff * (l.side + 1) ^ 2 := by
    rw [hStart, Nat.sub_zero]
    have h₁ : (l.side + 1) * l.side ≤ (l.side + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    have hs : l.side ≤ (l.side + 1) ^ 2 :=
      (Nat.le_succ _).trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hz : 1 ≤ (l.side + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hCoef : timeCoeff = T + 109 + 2 := by unfold timeCoeff T; omega
    calc
      _ = T * ((l.side + 1) * l.side) + 109 * l.side + 2 := by ring
      _ ≤ T * (l.side + 1) ^ 2 + 109 * (l.side + 1) ^ 2 + 2 * (l.side + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left T h₁) (Nat.mul_le_mul_left 109 hs))
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 hz)
      _ = _ := by rw [hCoef]; ring
  exact ⟨y, hy.mono hTime, hyd, hym, fun j => hhy j j.isLt, fun a ha hb hc => hyf a ⟨ha, hb, hc⟩⟩

end Rubik.Cube.Slotnet61.SelectorSetup
