module

public import Rubik.CenterStageRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Run the fixed 61 stages over one read-only center grid. -/

@[expose] public section

namespace Rubik.Cube.CenterSolverRAM

open Cslib.WordRAM CenterStageRAM

abbrev Template := {s : StageTemplate // s ∈ certified61.templates}

def startStage : Code .standard 82 := ram[stop ← *cursor; cursor ← cursor + one]

/-- The machine code depends only on the fixed network's move templates. -/
def stagesCode : List Template → Code .standard 82
  | [] => .op (.copy output output)
  | t :: ts => .seq startStage (.seq (CenterStageRAM.code t.val.word) (stagesCode ts))

def code : Code .standard 82 := stagesCode certified61.templates.attach

def Params.headerSpan (p : Params) : ℕ := 1 + fieldCount * p.strips

def headers (p : Params) : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | stage, base, count + 1 =>
    let next := base + Params.headerSpan p
    next :: (p.headers stage (List.range p.strips) ++ headers p (stage + 1) next count)

theorem headers_length (p : Params) (stage base count : ℕ) :
    (headers p stage base count).length = count * Params.headerSpan p := by
  induction count generalizing stage base with
  | zero => simp [headers]
  | succ k ih =>
    simp only [headers, List.length_cons, List.length_append, p.headers_length, List.length_range,
      ih, Nat.succ_mul, Params.headerSpan]
    omega

def words {m : ℕ} (w : ℕ) (q : State m) : ℕ → List Template → List (Move m)
  | _, [] => []
  | t, a :: as =>
    SortedCenterPlan.stageWord (certified61.realize m a) (permnet61Mask q t) w ++
      words w q (t + 1) as

theorem words_eq {m : ℕ} (w : ℕ) (q : State m) (t : ℕ) (ts : List Template) :
    words w q t ts = SortedCenterPlan.plan w (ts.map (certified61.realize m))
      (fun j => permnet61Mask q (j + t)) := by
  induction ts generalizing t with
  | nil => rfl
  | cons a as ih =>
    simp only [words, List.map_cons, SortedCenterPlan.plan, Nat.zero_add, ih]
    congr 2
    funext j
    congr 1
    omega

def perStageCost (p : Params) : ℕ :=
  p.strips * (49 + CenterStripRAM.cost p.fullLayout) + 4

def perStageCapacity (p : Params) : ℕ := CenterStripRAM.outputCapacity p.fullLayout * p.strips

theorem perStageCost_le (p : Params) (hw : 0 < p.width) (hwm : p.width ≤ p.m)
    (hl : Nat.log 2 (p.m + 1) + 1 ≤ 4 * p.width) :
    perStageCost p ≤ 4538 * p.m ^ 2 := by
  have h := CenterStripRAM.stageCost_le p.fullLayout hw hwm hl rfl
  change p.strips * CenterStripRAM.cost p.fullLayout ≤ 4436 * p.m ^ 2 at h
  have hm : 1 ≤ p.m := hw.trans_le hwm
  have hn : p.strips ≤ 2 * p.m := by
    have hdiv := Nat.div_le_self p.m p.width
    unfold Params.strips
    omega
  have h49 := Nat.mul_le_mul_right 49 hn
  have hsq : p.m ≤ p.m ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hm
  unfold perStageCost
  rw [Nat.mul_add]
  nlinarith only [h, h49, hsq, hm]

theorem perStageCapacity_le (p : Params) (hw : 0 < p.width) (hwm : p.width ≤ p.m) :
    perStageCapacity p ≤ 240 * p.m ^ 2 := by
  have hn : p.strips * p.width ≤ 2 * p.m := by
    have := Nat.div_mul_le_self p.m p.width
    unfold Params.strips
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hx : p.width + 2 ≤ 3 * p.width := by omega
  unfold perStageCapacity CenterStripRAM.outputCapacity
  change 40 * ((p.width + 2) * p.m) * p.strips ≤ 240 * p.m ^ 2
  calc
    _ ≤ 40 * ((3 * p.width) * p.m) * p.strips := by gcongr
    _ = (120 * p.m) * (p.strips * p.width) := by ring
    _ ≤ (120 * p.m) * (2 * p.m) := Nat.mul_le_mul_left _ hn
    _ = _ := by ring

private theorem startStage_exec {W : ℕ} (x : Data 82) (next : ℕ)
    (hinput : x.mem (x.regs cursor) = next) (hone : x.regs one = 1)
    (hfit : Fits W (x.regs cursor + 1)) :
    ExecWithin W startStage x ((x.set stop next).set cursor (x.regs cursor + 1)) 2 := by
  unfold startStage
  ram_eval [hinput, hone, hfit]


set_option maxHeartbeats 1200000 in
theorem exec_stages {W : ℕ} {p : Params} (hp : Valid W p)
    (t : ℕ) (ts : List Template) (scramble : List (Move p.m)) (x : Data 82)
    (hone : x.regs one = 1)
    (hh : Block.HoldsList (x.regs cursor) (headers p t (x.regs cursor) ts.length) x.mem)
    (hhEnd : x.regs cursor + ts.length * Params.headerSpan p ≤ p.masks)
    (hcolors : CenterPlanRAM.InputColors p.colors (execute scramble solved) x.mem)
    (htable : ∀ k < 6 ^ 24, x.mem (p.table + k) = orbitRoutingTable k)
    (hd : p.table + 6 ^ 24 ≤ x.regs output)
    (hout : Fits W (x.regs output + ts.length * perStageCapacity p)) :
    let word := (words p.width (execute scramble solved) t ts).map ColumnTurnsRAM.encodeMove
    ∃ y, ExecWithin W (stagesCode ts) x y (ts.length * perStageCost p + 1) ∧
      y.regs cursor = x.regs cursor + ts.length * Params.headerSpan p ∧ y.regs one = 1 ∧
      y.regs output = x.regs output + word.length ∧ word.length ≤ ts.length * perStageCapacity p ∧
      Block.HoldsList (x.regs output) word y.mem ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs output ∨ x.regs output + word.length ≤ a) → y.mem a = x.mem a := by
  induction ts generalizing x t with
  | nil =>
    refine ⟨x, ?_, by simp, hone, by simp [words], by simp [words], ?_, fun _ _ => rfl⟩
    · have he : x.set output (x.regs output) = x := by cases x; simp [Data.set]
      simpa only [stagesCode, List.length_nil, Nat.zero_mul, Nat.zero_add, he] using
        (ExecWithin.copy (w := W) (d := output) (s := output) (x := x))
    · intro i
      exact i.elim0
  | cons tpl ts ih =>
    let base := x.regs cursor
    let next := base + Params.headerSpan p
    let js := List.range p.strips
    let host := p.headers t js
    let pending := headers p (t + 1) next ts.length
    let q := execute scramble solved
    let word := (SortedCenterPlan.stageWord (certified61.realize p.m tpl)
      (permnet61Mask q t) p.width).map ColumnTurnsRAM.encodeMove
    let rest := (words p.width q (t + 1) ts).map ColumnTurnsRAM.encodeMove
    let hspan := Params.headerSpan p
    let cap := perStageCapacity p
    have hpEnd := hp.workspace_end
    have hcolorsEnd := hp.colors_end
    have hEnd : base + (ts.length + 1) * hspan ≤ p.masks := hhEnd
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm] at hEnd
    have hnext : next ≤ p.masks := by
      change base + hspan ≤ p.masks
      omega
    have hhost : host.length = fieldCount * p.strips := by simp [host, js, p.headers_length]
    have hspan' : next = base + 1 + host.length := by
      change base + (1 + fieldCount * p.strips) = base + 1 + host.length
      rw [hhost, Nat.add_assoc]
    change Block.HoldsList base ([next] ++ (host ++ pending)) x.mem at hh
    have hread : x.mem base = next := by simpa using hh.get 0 (by simp)
    let u := (x.set stop next).set cursor (base + 1)
    have hu : ExecWithin W startStage x u 2 :=
      startStage_exec x next hread hone (hp.table_fits.of_le (by omega))
    have huc : u.regs cursor = base + 1 := by simp [u]
    have hus : u.regs stop = next := by simp +decide [u]
    have huo : u.regs one = 1 := by simpa +decide [u] using hone
    have hud : u.regs output = x.regs output := by simp +decide [u]
    have hblocks := Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp hh).2
    have hh₁ : Block.HoldsList (u.regs cursor) host u.mem := by
      change Block.HoldsList (u.regs cursor) host x.mem
      simpa only [huc, List.length_singleton] using hblocks.1
    have hc₁ : Fits W (u.regs output + cap) := by
      apply hout.of_le
      rw [hud, List.length_cons, Nat.succ_mul]
      change _ ≤ x.regs output + (ts.length * cap + cap)
      omega
    obtain ⟨v, hv, hvc, _, hvo, hvd, hvl, hvStore, hvFrame⟩ :=
      exec_strips hp t tpl scramble js (fun j hj => List.mem_range.mp hj)
        u huo (by rw [hus, huc]; exact hspan') (by rw [hus]; exact hnext) hh₁
        hcolors htable (by rwa [hud]) (by simpa [js, perStageCapacity] using (show Fits W (u.regs output + perStageCapacity p) from hc₁))
    rw [hus] at hvc
    change v.regs output = u.regs output + word.length at hvd
    rw [hud] at hvd
    have hvLen : word.length ≤ cap := by
      change word.length ≤ _ at hvl
      rw [List.length_range] at hvl
      exact hvl
    have hvRead (a : ℕ) (ha : a < p.masks) : v.mem a = x.mem a :=
      hvFrame a ⟨Or.inl ha, Or.inl (by rw [hud]; omega)⟩
    have hh₂ : Block.HoldsList (v.regs cursor) (headers p (t + 1) (v.regs cursor) ts.length) v.mem := by
      rw [hvc]
      change Block.HoldsList next pending v.mem
      have hh' : Block.HoldsList next pending x.mem := by
        simpa only [List.length_singleton, ← hspan'] using hblocks.2
      apply hh'.frame
      intro a _ ha
      apply hvRead
      have hl : pending.length = ts.length * hspan := headers_length p _ _ _
      rw [hl] at ha
      change base + hspan + ts.length * hspan ≤ p.masks at hEnd
      dsimp [next] at ha
      omega
    have hvColors : CenterPlanRAM.InputColors p.colors q v.mem := by
      intro k hk i
      have hi := i.isLt
      rw [hvRead _ (by omega), hcolors _ hk]
    have hvTable : ∀ k < 6 ^ 24, v.mem (p.table + k) = orbitRoutingTable k := by
      intro k hk
      rw [hvFrame _ ⟨Or.inr (by omega), Or.inl (by rw [hud]; omega)⟩]
      exact htable k hk
    have hvFit : Fits W (v.regs output + ts.length * cap) := hout.of_le (by
      rw [hvd, List.length_cons, Nat.succ_mul]
      change _ ≤ x.regs output + (ts.length * cap + cap)
      omega)
    obtain ⟨y, hy, hyc, hyo, hyd, hyl, hyStore, hyFrame⟩ :=
      ih (t + 1) v hvo hh₂ (by rwa [hvc]) hvColors hvTable (by omega) hvFit
    change Block.HoldsList (u.regs output) word v.mem at hvStore
    change Block.HoldsList (v.regs output) rest y.mem at hyStore
    have hw : (words p.width q t (tpl :: ts)).map ColumnTurnsRAM.encodeMove = word ++ rest := by
      rw [words, List.map_append]
    change ∃ y, ExecWithin W (stagesCode (tpl :: ts)) x y ((tpl :: ts).length * perStageCost p + 1) ∧
      y.regs cursor = base + (tpl :: ts).length * hspan ∧ y.regs one = 1 ∧
      y.regs output = x.regs output + ((words p.width q t (tpl :: ts)).map ColumnTurnsRAM.encodeMove).length ∧
      ((words p.width q t (tpl :: ts)).map ColumnTurnsRAM.encodeMove).length ≤ (tpl :: ts).length * cap ∧
      Block.HoldsList (x.regs output) ((words p.width q t (tpl :: ts)).map ColumnTurnsRAM.encodeMove) y.mem ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs output ∨ x.regs output + ((words p.width q t (tpl :: ts)).map ColumnTurnsRAM.encodeMove).length ≤ a) →
        y.mem a = x.mem a
    rw [hw]
    refine ⟨y, ?_, ?_, hyo, ?_, ?_, ?_, ?_⟩
    · unfold stagesCode
      apply (hu.seq (hv.seq hy)).mono
      simp only [List.length_range, js, perStageCost, List.length_cons, Nat.succ_mul]
      omega
    · rw [hyc, hvc, List.length_cons, Nat.succ_mul]
      change base + hspan + ts.length * hspan = base + (ts.length * hspan + hspan)
      rw [Nat.add_assoc, Nat.add_comm hspan]
    · change y.regs output = v.regs output + rest.length at hyd
      rw [hyd, hvd, List.length_append, Nat.add_assoc]
    · change rest.length ≤ ts.length * cap at hyl
      rw [List.length_append, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add hvLen hyl).trans_eq (Nat.add_comm ..)
    · rw [hud] at hvStore
      refine (hvStore.frame ?_).append (by rwa [← hvd])
      intro a ha hlt
      exact hyFrame a ⟨Or.inr (by omega), Or.inl (by omega)⟩
    · intro a ha
      have ha' : a < x.regs output ∨ x.regs output + word.length + rest.length ≤ a := by
        simpa only [List.length_append, Nat.add_assoc] using ha.2
      have hvf : a < u.regs output ∨ u.regs output + word.length ≤ a := by rw [hud]; omega
      have hyf : a < v.regs output ∨ v.regs output + rest.length ≤ a := by rw [hvd]; omega
      exact (hyFrame a ⟨ha.1, hyf⟩).trans (hvFrame a ⟨ha.1, hvf⟩)


theorem words_eq_sortedPlan {m w : ℕ} (q : State m) :
    words w q 0 certified61.templates.attach = permnet61SortedPlan w q := by
  rw [words_eq, permnet61SortedPlan, cached61Mask_eq]
  simp only [Nat.add_zero, CertifiedSchedule.stages]

def auxiliaryWords (p : Params) : ℕ :=
  61 * Params.headerSpan p + p.fullLayout.workspace + 6 ^ 24 + 82

theorem auxiliaryWords_le (p : Params) (hw : 0 < p.width) (hwm : p.width ≤ p.m)
    (hlog : p.width ≤ Nat.log2 (p.m + 1)) :
    auxiliaryWords p ≤ 2930 * (p.m * (Nat.log2 (p.m + 1) + 2)) + 6 ^ 24 + 82 := by
  have hm : 1 ≤ p.m := hw.trans_le hwm
  have hlen : p.strips ≤ 2 * p.m := by
    have := Nat.div_le_self p.m p.width
    unfold Params.strips
    omega
  have hs := Permnet61StripRAM.workspace_le p.fullLayout hlog
  change p.fullLayout.workspace ≤ p.m * (Nat.log2 (p.m + 1) + 2) at hs
  have hprod : p.m ≤ p.m * (Nat.log2 (p.m + 1) + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  change 61 * (1 + 23 * p.strips) + p.fullLayout.workspace + _ + _ ≤ _
  omega

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- Execute permnet61 from the stored orbit colors of a reachable,
preprocessed even cube. The output region contains the encoded solution. -/
theorem exec {W : ℕ} {p : Params} (hp : Valid W p)
    (hlog₁ : Nat.log 2 (p.m + 1) + 1 ≤ 4 * p.width)
    (hlog₂ : p.width ≤ Nat.log2 (p.m + 1))
    (scramble : List (Move p.m)) (x : Data 82)
    (hone : x.regs one = 1)
    (hh : Block.HoldsList (x.regs cursor) (headers p 0 (x.regs cursor) 61) x.mem)
    (hhEnd : x.regs cursor + 61 * Params.headerSpan p ≤ p.masks)
    (hcolors : CenterPlanRAM.InputColors p.colors (execute scramble solved) x.mem)
    (htable : ∀ k < 6 ^ 24, x.mem (p.table + k) = orbitRoutingTable k)
    (hd : p.table + 6 ^ 24 ≤ x.regs output)
    (hout : Fits W (x.regs output + 61 * perStageCapacity p))
    (hprep : ∀ (i : Fin p.m) (s : Sticker p.m), OneDepth i.succ s →
      execute scramble solved s = solved s) :
    let word := permnet61SortedPlan p.width (execute scramble solved)
    ∃ y, ExecWithin W code x y (276819 * p.m ^ 2) ∧
      Solves word (execute scramble solved) ∧
      Block.HoldsList (x.regs output) (word.map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs output = x.regs output + word.length ∧
      auxiliaryWords p ≤ 2930 * (p.m * (Nat.log2 (p.m + 1) + 2)) + 6 ^ 24 + 82 ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs output ∨ x.regs output + word.length ≤ a) → y.mem a = x.mem a := by
  have hlen : certified61.templates.attach.length = 61 := by
    rw [List.length_attach]
    exact physical61Templates_length
  obtain ⟨y, he, _, _, hdest, _, hstore, hmem⟩ :=
    exec_stages hp 0 certified61.templates.attach scramble x hone
      (by simpa only [hlen] using hh) (by simpa only [hlen] using hhEnd)
      hcolors htable hd (by simpa only [hlen] using hout)
  rw [hlen] at he
  rw [words_eq_sortedPlan, List.length_map] at hdest
  rw [words_eq_sortedPlan] at hstore
  have htime := Nat.mul_le_mul_left 61 (perStageCost_le p hp.width_pos hp.width_le hlog₁)
  have hm : 0 < p.m := hp.width_pos.trans_le hp.width_le
  have hsq : 1 ≤ p.m ^ 2 := Nat.pow_pos hm
  refine ⟨y, he.mono (by nlinarith only [htime, hsq]), ?_, hstore, hdest,
    auxiliaryWords_le p hp.width_pos hp.width_le hlog₂, ?_⟩
  · change execute (permnet61SortedPlan p.width (execute scramble solved)) (execute scramble solved) = solved
    funext s
    have h := permnet61SortedPlan_correct hp.width_pos scramble s
    rcases sticker_covered hm s with ⟨i, hi⟩ | hs
    · exact (h.1 ⟨i, hi⟩).trans (hprep i s hi)
    · exact h.2 hs
  · simpa only [words_eq_sortedPlan, List.length_map] using hmem

end Rubik.Cube.CenterSolverRAM
