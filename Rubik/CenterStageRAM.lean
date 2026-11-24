module

public import Rubik.CenterPlanInput
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! A uniform word-RAM stage reads its strip layouts from a compact header. -/

@[expose] public section

namespace Rubik.Cube.CenterStageRAM

open Cslib.WordRAM Network
open StripRecordsRAM.Sorted (prepareBank sortBank)
open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits passes)

def bank (r : Fin 79) : Fin 82 := Fin.castLE (by decide) r
private theorem bank_injective : Function.Injective bank := Fin.castLE_injective (by decide)

abbrev cursor : Fin 82 := 79
abbrev one : Fin 82 := 80
abbrev stop : Fin 82 := 81

abbrev routing (r : Fin 17) : Fin 82 :=
  bank (CenterStripRAM.routeBank (Permnet61StripRAM.routeBank r))

abbrev records (r : Fin 28) : Fin 82 :=
  bank (CenterStripRAM.routeBank (Permnet61StripRAM.recordsBank r))

abbrev emitter (r : Fin 34) : Fin 82 := bank (CenterStripRAM.emitBank r)
abbrev output : Fin 82 := emitter StripTurnsRAM.dest

/-- The destination register is shared across all strips. -/
def fields (l : Permnet61StripRAM.Layout) (b : ℕ) : List (Fin 82 × ℕ) :=
  [(routing OrbitStripRAM.orbit, 0), (routing OrbitStripRAM.limit, l.count),
   (routing OrbitStripRAM.source, l.colors), (routing OrbitStripRAM.dest, l.masks),
   (routing OrbitStripRAM.tableBase, l.table), (routing OrbitStripRAM.one, 1),
   (routing OrbitStripRAM.blockSize, 24),
   (records (prepareBank StripRecordsRAM.column), 0),
   (records (prepareBank StripRecordsRAM.input), l.masks),
   (records (prepareBank StripRecordsRAM.output), l.records),
   (records (prepareBank (StripRecordsRAM.bank StripMaskRAM.limit)), l.rows),
   (records (prepareBank StripRecordsRAM.columns), l.cols),
   (records (prepareBank (StripRecordsRAM.bank StripMaskRAM.stage)), l.stage),
   (records (prepareBank StripRecordsRAM.constOne), 1), (records (sortBank len), l.cols),
   (records (sortBank src), l.records), (records (sortBank dst), l.records + l.cols),
   (records (sortBank bits), l.keyBits),
   (emitter StripTurnsRAM.height, l.rows), (emitter StripTurnsRAM.firstRow, b),
   (emitter StripTurnsRAM.cols, l.cols), (emitter StripTurnsRAM.limit, l.cols),
   (emitter StripTurnsRAM.sentinel, 2 ^ l.rows)]

abbrev fieldCount : ℕ := 23

def descriptor (l : Permnet61StripRAM.Layout) (b : ℕ) : List ℕ := (fields l b).map Prod.snd

@[simp] theorem descriptor_length (l : Permnet61StripRAM.Layout) (b : ℕ) :
    (descriptor l b).length = fieldCount := rfl

def loadFields : List (Fin 82) → Code .standard 82
  | [] => .op (.copy cursor cursor)
  | r :: rs => .seq (ram[r ← *cursor; cursor ← cursor + one]) (loadFields rs)

def loaded (x : Data 82) (values : List (Fin 82 × ℕ)) : Data 82 :=
  (values.foldl (fun y (r,v) => y.set r v) x).set cursor (x.regs cursor + values.length)

private theorem loadFields_exec {W : ℕ} (x : Data 82) (values : List (Fin 82 × ℕ))
    (hfields : ∀ p ∈ values, p.1 ≠ cursor ∧ p.1 ≠ one)
    (hone : x.regs one = 1)
    (hmem : Block.HoldsList (x.regs cursor) (values.map Prod.snd) x.mem)
    (hfit : Fits W (x.regs cursor + values.length)) :
    ExecWithin W (loadFields (values.map Prod.fst)) x (loaded x values) (2 * values.length + 1) := by
  induction values generalizing x with
  | nil =>
    simpa [loadFields, loaded, Data.set] using
      (ExecWithin.copy (x := x) (d := cursor) (s := cursor) (w := W))
  | cons p ps ih =>
    rcases p with ⟨r, v⟩
    obtain ⟨hrc, hro⟩ := hfields (r, v) (by simp)
    let u := (x.set r v).set cursor (x.regs cursor + 1)
    have huc : u.regs cursor = x.regs cursor + 1 := by simp [u, Data.set]
    have huo : u.regs one = 1 := by simpa +decide [u, Data.set, Ne.symm hro] using hone
    have hread : x.mem (x.regs cursor) = v := by simpa using hmem.get 0 (by simp)
    have hstep : ExecWithin W (ram[r ← *cursor; cursor ← cursor + one]) x u 2 := by
      have hnext := hfit.of_le (show x.regs cursor + 1 ≤ _ by simp)
      have hv : Fits W (x.regs cursor + 1) := hnext
      ram_eval [u, hone, hread, hv, hrc, hro, Ne.symm hrc, Ne.symm hro]
    have hm : Block.HoldsList (u.regs cursor) (ps.map Prod.snd) u.mem := by
      rw [huc]
      exact (Block.holdsList_append_iff.mp (show Block.HoldsList _ ([v] ++ ps.map Prod.snd) _ from hmem)).2
    have htail := ih u (fun q hq => hfields q (by simp [hq])) huo hm (by
      rw [huc]
      simpa [Nat.add_assoc, Nat.add_comm 1] using hfit)
    have he : loaded u ps = loaded x ((r,v) :: ps) := by
      have aux (ys : List (Fin 82 × ℕ)) (s : Data 82) (z : ℕ)
          (h : ∀ p ∈ ys, p.1 ≠ cursor) :
          ys.foldl (fun y (r',v') => y.set r' v') (s.set cursor z) =
            (ys.foldl (fun y (r',v') => y.set r' v') s).set cursor z := by
        induction ys generalizing s with
        | nil => rfl
        | cons a ys ih =>
          rcases a with ⟨r',v'⟩
          simp only [List.foldl_cons]
          have hne := h (r',v') (by simp)
          have hc : (s.set cursor z).set r' v' = (s.set r' v').set cursor z := by
            cases s
            simp [Data.set, Function.update_comm hne.symm]
          rw [hc]
          exact ih _ (fun p hp => h p (by simp [hp]))
      unfold loaded
      simp only [List.foldl_cons, List.length_cons, huc, u]
      rw [aux ps _ _ (fun q hq => (hfields q (by simp [hq])).1), Data.set_set]
      congr 1
      omega
    rw [← he]
    exact (hstep.seq htail).mono (by simp; omega)

def setup : Code .standard 82 := loadFields ((fields ⟨0,0,0,0,0,0,0⟩ 0).map Prod.fst)

def step (word : List (Move 2)) : Code .standard 82 :=
  .seq setup ((CenterStripRAM.code word).rename bank)

def code (word : List (Move 2)) : Code .standard 82 := .loop (.lt cursor stop) (step word)


private theorem setupFields_safe :
    ((fields ⟨0,0,0,0,0,0,0⟩ 0).map Prod.fst).all
      (fun r => decide (r ≠ cursor ∧ r ≠ one)) = true := by decide

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
private theorem setup_exec {W : ℕ} (l : Permnet61StripRAM.Layout) (b : ℕ) (x : Data 82)
    (hone : x.regs one = 1)
    (hmem : Block.HoldsList (x.regs cursor) (descriptor l b) x.mem)
    (hfit : Fits W (x.regs cursor + fieldCount)) :
    ∃ u, ExecWithin W setup x u 47 ∧
      u.mem = x.mem ∧ u.regs cursor = x.regs cursor + fieldCount ∧
      u.regs one = x.regs one ∧ u.regs stop = x.regs stop ∧ u.regs output = x.regs output ∧
      Permnet61StripRAM.RoutingRegisters l
        (((u.comap bank).comap CenterStripRAM.routeBank).comap Permnet61StripRAM.routeBank) ∧
      Permnet61StripRAM.RecordRegisters l
        (((u.comap bank).comap CenterStripRAM.routeBank).comap Permnet61StripRAM.recordsBank) ∧
      CenterStripRAM.EmitRegisters l b (x.regs output) ((u.comap bank).comap CenterStripRAM.emitBank) := by
  have hf : ∀ p ∈ fields l b, p.1 ≠ cursor ∧ p.1 ≠ one := by
    intro p hp
    have hm : p.1 ∈ (fields ⟨0,0,0,0,0,0,0⟩ 0).map Prod.fst :=
      show p.1 ∈ (fields l b).map Prod.fst from List.mem_map_of_mem hp
    exact of_decide_eq_true (List.all_eq_true.mp setupFields_safe p.1 hm)
  let u := loaded x (fields l b)
  have hn : (fields l b).map Prod.fst = (fields ⟨0,0,0,0,0,0,0⟩ 0).map Prod.fst := rfl
  have hlen : (fields l b).length = fieldCount := rfl
  have he := loadFields_exec x _ hf hone hmem (by rw [hlen]; exact hfit)
  rw [hn, hlen] at he
  refine ⟨u, he, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · unfold Permnet61StripRAM.RoutingRegisters
    and_intros <;> rfl
  · unfold Permnet61StripRAM.RecordRegisters
    and_intros <;> rfl
  · unfold CenterStripRAM.EmitRegisters
    and_intros <;> rfl


/-- The address ranges and sizes shared by the strips of a stage. -/
structure Params where
  m : ℕ
  width : ℕ
  colors : ℕ
  masks : ℕ
  table : ℕ

def Params.stripLayout (p : Params) (t j : ℕ) : Permnet61StripRAM.Layout :=
  CenterPlanRAM.layout p.m p.width t j p.colors p.masks p.table

def Params.fullLayout (p : Params) : Permnet61StripRAM.Layout :=
  ⟨p.width, p.m, p.colors, p.masks, p.table, 0, stripWordWidth p.m p.width⟩

def Params.strips (p : Params) : ℕ := p.m / p.width + 1

def Params.headers (p : Params) (t : ℕ) (js : List ℕ) : List ℕ :=
  js.flatMap fun j => descriptor (p.stripLayout t j) (p.width * j)

theorem Params.headers_length (p : Params) (t : ℕ) (js : List ℕ) :
    (p.headers t js).length = fieldCount * js.length := by
  induction js with
  | nil => simp [headers]
  | cons j js ih => simp [headers, descriptor_length, Nat.mul_succ, ← ih, Nat.add_comm]

structure Valid (W : ℕ) (p : Params) : Prop where
  width_pos : 0 < p.width
  width_le : p.width ≤ p.m
  colors_end : p.colors + 24 * (p.m * p.m) ≤ p.masks
  workspace_end : p.masks + p.fullLayout.workspace ≤ p.table
  table_fits : Fits W (p.table + 6 ^ 24)
  mask_fits : Fits W (2 ^ p.width)
  key_fits : Fits W (2 ^ p.width * p.m)
  bits_fit : Fits W p.fullLayout.keyBits
  turns_fit : Fits W (18 * (p.m + 1))

private theorem strip_bounds {W : ℕ} {p : Params} (hp : Valid W p) {t j : ℕ}
    (hj : j < p.strips) :
    let l := p.stripLayout t j
    l.colors + 24 * l.count ≤ p.masks ∧
      l.workspace ≤ p.fullLayout.workspace ∧
      Fits W (2 ^ l.rows) ∧ Fits W (2 ^ l.rows * l.cols) ∧
      2 ^ l.rows * l.cols ≤ 2 ^ l.keyBits ∧ Fits W l.keyBits ∧
      p.width * j + l.rows ≤ l.cols ∧ CenterStripRAM.outputCapacity l ≤
        CenterStripRAM.outputCapacity p.fullLayout := by
  intro l
  have hj' : j ≤ p.m / p.width := by have := hj; unfold Params.strips at this; omega
  have hh : l.rows ≤ p.width := min_le_left _ _
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  refine ⟨(CenterPlanRAM.layout_end (t := t) (masks := p.masks) (table := p.table)
    hj' hp.width_pos).trans hp.colors_end, ?_, hp.mask_fits.of_le hpow,
    hp.key_fits.of_le (Nat.mul_le_mul_right _ hpow), ?_, ?_, ?_, ?_⟩
  · change l.rows * p.m + 2 * p.m ≤ p.width * p.m + 2 * p.m
    gcongr
  · change 2 ^ l.rows * p.m ≤ 2 ^ (l.rows + Cslib.Algorithms.WordRAM.RadixSort.layoutWidth p.m)
    rw [Nat.pow_add]
    gcongr
    exact ((Cslib.Algorithms.WordRAM.RadixSort.layout_fits p.m).1.of_le (by omega)).le
  · apply hp.bits_fit.of_le
    change l.rows + _ ≤ p.width + _
    gcongr
  · have hb : p.width * j ≤ p.m :=
      (Nat.mul_le_mul_left _ hj').trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..)
    have hmin : l.rows ≤ p.m - p.width * j := min_le_right _ _
    change p.width * j + l.rows ≤ p.m
    omega
  · change 40 * ((l.rows + 2) * p.m) ≤ 40 * ((p.width + 2) * p.m)
    gcongr

theorem stripCost_le (p : Params) (t j : ℕ) :
    CenterStripRAM.cost (p.stripLayout t j) ≤ CenterStripRAM.cost p.fullLayout := by
  have hh : (p.stripLayout t j).rows ≤ p.width := min_le_left _ _
  unfold CenterStripRAM.cost Permnet61StripRAM.Layout.cost Permnet61StripRAM.Layout.count
    StripRecordsRAM.prepareTime Cslib.Algorithms.WordRAM.RadixSort.timeBound
  simp only [Params.fullLayout, stripWordWidth]
  have he : (p.stripLayout t j).cols = p.m := rfl
  simp only [he]
  gcongr
  exact Nat.add_le_add_right hh _

private theorem step_exec {W j : ℕ} {p : Params} (hp : Valid W p) (hj : j < p.strips)
    (t : ℕ) (tpl : {s : StageTemplate // s ∈ certified61.templates})
    (scramble : List (Move p.m)) (x : Data 82)
    (hone : x.regs one = 1)
    (hheader : Block.HoldsList (x.regs cursor) (descriptor (p.stripLayout t j) (p.width * j)) x.mem)
    (hhfit : Fits W (x.regs cursor + fieldCount))
    (hcolors : CenterPlanRAM.InputColors p.colors (execute scramble solved) x.mem)
    (htable : ∀ k < 6 ^ 24, x.mem (p.table + k) = orbitRoutingTable k)
    (hd : p.table + 6 ^ 24 ≤ x.regs output)
    (hout : Fits W (x.regs output + CenterStripRAM.outputCapacity p.fullLayout)) :
    let s := SortedCenterPlan.strip (certified61.realize p.m tpl)
      (permnet61Mask (execute scramble solved) t) p.width j
    let word := s.map ColumnTurnsRAM.encodeMove
    ∃ y, ExecWithin W (step tpl.val.word) x y (47 + CenterStripRAM.cost p.fullLayout) ∧
      y.regs cursor = x.regs cursor + fieldCount ∧ y.regs one = 1 ∧ y.regs stop = x.regs stop ∧
      y.regs output = x.regs output + word.length ∧ word.length ≤ CenterStripRAM.outputCapacity p.fullLayout ∧
      Block.HoldsList (x.regs output) word y.mem ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs output ∨ x.regs output + word.length ≤ a) → y.mem a = x.mem a := by
  let l := p.stripLayout t j
  let b := p.width * j
  let q := execute scramble solved
  let input := fun k => CenterPlanRAM.orbitColors q (b * p.m + k)
  have hj' : j ≤ p.m / p.width := by have := hj; unfold Params.strips at this; omega
  obtain ⟨u, hu, hum, huc, huo, hus, hud, hr, hc, he⟩ := setup_exec l b x hone hheader hhfit
  obtain ⟨hce, hspace, hwidth, hkey, hcompare, hbits, hb, hcapacity⟩ := strip_bounds hp (t := t) hj
  have hcolor := CenterPlanRAM.input_strip (t := t) (masks := p.masks) (table := p.table)
    hcolors hj' hp.width_pos
  have hw : tpl.val.word.length ≤ 40 := of_decide_eq_true
    (List.all_eq_true.mp certified61.lengths tpl.val tpl.property)
  have hucolor : ∀ k < l.count, ∀ c : Fin 24,
      u.mem (l.colors + 24 * k + c.val) = (input k c).val := hum ▸ hcolor
  have hutable : ∀ k < 6 ^ 24, u.mem (l.table + k) = orbitRoutingTable k := hum ▸ htable
  obtain ⟨y, hy, hySpec, hyFrame⟩ := ExecWithin.rename_post bank_injective
    (CenterStripRAM.exec l (u.comap bank) input tpl.val.word hr hc he hce
      ((Nat.add_le_add_left hspace _).trans hp.workspace_end)
      hp.table_fits hwidth hkey hcompare hbits hucolor
      hutable (fun k _ => CenterPlanRAM.orbitColors_reorders scramble _)
      (hp.width_pos.trans_le hp.width_le) hb hp.turns_fit hw hd
      (hout.of_le (Nat.add_le_add_left hcapacity _)))
  obtain ⟨hperm, hsorted, hstore, hlen, hdest, hframe⟩ := hySpec
  let hit := Permnet61StripRAM.stageMask l input
  let keys := passes l.keyBits (stripRecords hit)
  change keys.Perm (stripRecords hit) at hperm
  change keys.Pairwise (· < ·) at hsorted
  have hmask : hit = fun a k => permnet61Mask q t (SortedCenterPlan.rows p.m p.width j a) k :=
    CenterPlanRAM.strip_mask q
  have hdiag (a : Fin l.rows) : hit a (SortedCenterPlan.rows p.m p.width j a) = false := by
    rw [hmask]
    simp [permnet61Mask]
  have hm : CenterStripRAM.moves l b tpl.val.word keys =
      (SortedCenterPlan.strip (certified61.realize p.m tpl) (permnet61Mask q t) p.width j).map
        ColumnTurnsRAM.encodeMove := by
    refine (CenterStripRAM.moves_eq_emit l b (SortedCenterPlan.rows p.m p.width j)
      (fun _ => rfl) (hp.width_pos.trans_le hp.width_le) certified61 tpl hit hdiag keys hperm hsorted).trans ?_
    simp only [keys, hmask]
    rfl
  change Block.HoldsList _ (CenterStripRAM.moves l b tpl.val.word keys) y.mem at hstore
  change (CenterStripRAM.moves l b tpl.val.word keys).length ≤ _ at hlen
  change y.regs output = _ + (CenterStripRAM.moves l b tpl.val.word keys).length at hdest
  rw [hm] at hstore hlen hdest hframe
  refine ⟨y, hu.seq (hy.mono (stripCost_le p t j)), ?_, ?_, ?_, hdest, hlen.trans hcapacity, hstore, ?_⟩
  · exact (hyFrame cursor (fun a => by intro h; have := congrArg Fin.val h; exact (Nat.ne_of_lt a.isLt) this)).trans huc
  · exact (hyFrame one (fun a => by intro h; have := congrArg Fin.val h; change a.val = 80 at this; omega)).trans
      (huo.trans hone)
  · exact (hyFrame stop (fun a => by intro h; have := congrArg Fin.val h; change a.val = 81 at this; omega)).trans hus
  · intro a ha
    rw [← hum]
    exact hframe a ⟨ha.1.elim Or.inl (fun h => Or.inr ((Nat.add_le_add_left hspace _).trans h)), ha.2⟩


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 3000 in
/-- Run every strip of a stage in order, with a shared work area and one
append-only output region. The color, header, and routing inputs are preserved. -/
theorem exec_strips {W : ℕ} {p : Params} (hp : Valid W p)
    (t : ℕ) (tpl : {s : StageTemplate // s ∈ certified61.templates})
    (scramble : List (Move p.m)) (js : List ℕ) (hjs : ∀ j ∈ js, j < p.strips)
    (x : Data 82) (hone : x.regs one = 1)
    (hstop : x.regs stop = x.regs cursor + (p.headers t js).length) (hheadEnd : x.regs stop ≤ p.masks)
    (hheader : Block.HoldsList (x.regs cursor) (p.headers t js) x.mem)
    (hcolors : CenterPlanRAM.InputColors p.colors (execute scramble solved) x.mem)
    (htable : ∀ k < 6 ^ 24, x.mem (p.table + k) = orbitRoutingTable k)
    (hd : p.table + 6 ^ 24 ≤ x.regs output)
    (hout : Fits W (x.regs output + CenterStripRAM.outputCapacity p.fullLayout * js.length)) :
    let word := (js.flatMap (SortedCenterPlan.strip (certified61.realize p.m tpl)
      (permnet61Mask (execute scramble solved) t) p.width)).map ColumnTurnsRAM.encodeMove
    ∃ y, ExecWithin W (code tpl.val.word) x y
          (js.length * (49 + CenterStripRAM.cost p.fullLayout) + 2) ∧
      y.regs cursor = x.regs stop ∧ y.regs stop = x.regs stop ∧ y.regs one = 1 ∧
      y.regs output = x.regs output + word.length ∧
      word.length ≤ CenterStripRAM.outputCapacity p.fullLayout * js.length ∧
      Block.HoldsList (x.regs output) word y.mem ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs output ∨ x.regs output + word.length ≤ a) → y.mem a = x.mem a := by
  induction js generalizing x with
  | nil =>
    have he : x.regs stop = x.regs cursor := by simpa [Params.headers] using hstop
    have hguard : ¬(Cond.lt cursor stop).Holds x := by
      change ¬x.regs cursor < x.regs stop
      omega
    refine ⟨x, ?_, he.symm, rfl, hone, by simp, by simp, ?_, fun _ _ => rfl⟩
    · simpa [code] using (ExecWithin.loop_exit (body := step tpl.val.word) (w := W) hguard)
    · intro i
      exact i.elim0
  | cons j js ih =>
    let cap := CenterStripRAM.outputCapacity p.fullLayout
    let strip := SortedCenterPlan.strip (certified61.realize p.m tpl)
      (permnet61Mask (execute scramble solved) t) p.width
    let word := (strip j).map ColumnTurnsRAM.encodeMove
    let rest := (js.flatMap strip).map ColumnTurnsRAM.encodeMove
    have hh : x.regs cursor + fieldCount + (p.headers t js).length = x.regs stop := by
      simpa [Params.headers, Nat.add_assoc] using hstop.symm
    have hguard : (Cond.lt cursor stop).Holds x := by
      change x.regs cursor < x.regs stop
      rw [← hh]
      have h : 0 < fieldCount := by decide
      omega
    have hfit : Fits W (x.regs cursor + fieldCount) := hp.table_fits.of_le (by have := hp.workspace_end; omega)
    have hh₁ : Block.HoldsList (x.regs cursor) (descriptor (p.stripLayout t j) (p.width * j)) x.mem :=
      (Block.holdsList_append_iff.mp (show Block.HoldsList _ (_ ++ _) _ from hheader)).1
    have hcap : Fits W (x.regs output + cap) := hout.of_le (by
      rw [List.length_cons, Nat.mul_succ]
      omega)
    obtain ⟨u, hu, huc, huo, hus, hud, hul, hstored, hframe⟩ :=
      step_exec hp (hjs j (by simp)) t tpl scramble x hone hh₁ hfit hcolors htable hd hcap
    change u.regs output = x.regs output + word.length at hud
    change word.length ≤ cap at hul
    change Block.HoldsList (x.regs output) word u.mem at hstored
    have hread (a : ℕ) (ha : a < p.masks) : u.mem a = x.mem a :=
      hframe a ⟨Or.inl ha, Or.inl (by have := hp.workspace_end; omega)⟩
    have huhead : Block.HoldsList (u.regs cursor) (p.headers t js) u.mem := by
      rw [huc, ← descriptor_length (p.stripLayout t j) (p.width * j)]
      apply (Block.holdsList_append_iff.mp (show Block.HoldsList _ (_ ++ _) _ from hheader)).2.frame
      intro a _ ha
      apply hread
      change a < x.regs cursor + (descriptor (p.stripLayout t j) (p.width * j)).length + (p.headers t js).length at ha
      rw [descriptor_length, hh] at ha
      exact ha.trans_le hheadEnd
    have hucolor : CenterPlanRAM.InputColors p.colors (execute scramble solved) u.mem := by
      intro k hk c
      have hc := c.isLt
      have := hp.colors_end
      rw [hread _ (by omega), hcolors _ hk]
    have hutable : ∀ k < 6 ^ 24, u.mem (p.table + k) = orbitRoutingTable k := by
      intro k hk
      rw [hframe _ ⟨Or.inr (by have := hp.workspace_end; omega), Or.inl (by omega)⟩, htable _ hk]
    obtain ⟨y, hy, hyc, hys, hyo, hyd, hyl, hrest, hyframe⟩ :=
      ih (fun k hk => hjs k (by simp [hk])) u huo (by rw [hus, huc, hh])
        (by rw [hus]; exact hheadEnd) huhead hucolor hutable (by omega)
        (hout.of_le (by rw [hud, List.length_cons, Nat.mul_succ]; omega))
    have hw : ((j :: js).flatMap strip).map ColumnTurnsRAM.encodeMove = word ++ rest := by
      simp [word, rest]
    change ∃ y, ExecWithin W (code tpl.val.word) x y
          ((j :: js).length * (49 + CenterStripRAM.cost p.fullLayout) + 2) ∧
      y.regs cursor = x.regs stop ∧ y.regs stop = x.regs stop ∧ y.regs one = 1 ∧
      y.regs output = x.regs output + ((j :: js).flatMap strip |>.map ColumnTurnsRAM.encodeMove).length ∧
      ((j :: js).flatMap strip |>.map ColumnTurnsRAM.encodeMove).length ≤ cap * (j :: js).length ∧
      Block.HoldsList (x.regs output) ((j :: js).flatMap strip |>.map ColumnTurnsRAM.encodeMove) y.mem ∧
      ∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
        (a < x.regs output ∨ x.regs output + ((j :: js).flatMap strip |>.map ColumnTurnsRAM.encodeMove).length ≤ a) →
        y.mem a = x.mem a
    rw [hw]
    change (∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
      (a < u.regs output ∨ u.regs output + rest.length ≤ a) → y.mem a = u.mem a) at hyframe
    change (∀ a, (a < p.masks ∨ p.masks + p.fullLayout.workspace ≤ a) ∧
      (a < x.regs output ∨ x.regs output + word.length ≤ a) → u.mem a = x.mem a) at hframe
    change y.regs output = u.regs output + rest.length at hyd
    change rest.length ≤ cap * js.length at hyl
    change Block.HoldsList (u.regs output) rest y.mem at hrest
    refine ⟨y, ?_, hyc.trans hus, hys.trans hus, hyo, ?_, ?_, ?_, ?_⟩
    · exact (ExecWithin.loop_iter hguard hu hy).mono (by simp [List.length_cons, Nat.succ_mul]; omega)
    · rw [hyd, hud, List.length_append, Nat.add_assoc]
    · rw [List.length_append, List.length_cons, Nat.mul_succ]
      exact (Nat.add_le_add hul hyl).trans_eq (Nat.add_comm ..)
    · apply (hstored.frame ?_).append
      · rw [← hud]
        exact hrest
      · intro a ha hlt
        exact hyframe a ⟨Or.inr (by have := hp.workspace_end; omega), Or.inl (by omega)⟩
    · intro a ha
      simp only [List.length_append] at ha
      exact (hyframe a ⟨ha.1, by rw [hud]; omega⟩).trans (hframe a ⟨ha.1, by omega⟩)

end Rubik.Cube.CenterStageRAM
