module

public import Rubik.RunTurnsRAM
public import Rubik.ColumnRunsRAM
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Scan and emit all the runs of a sorted strip on the word RAM. -/

@[expose] public section

namespace Rubik.Cube.StripTurnsRAM

open Cslib.WordRAM StripEmission

structure Layout where
  height : ℕ
  firstRow : ℕ
  cols : ℕ
  source : ℕ
  limit : ℕ
  sentinel : ℕ

abbrev cursor : Fin 34 := 0
abbrev limit : Fin 34 := 1
abbrev source : Fin 34 := 2
abbrev cols : Fin 34 := 3
abbrev firstRow : Fin 34 := 4
abbrev height : Fin 34 := 5
abbrev sentinel : Fin 34 := 6

def runBank (r : Fin 18) : Fin 34 := Fin.castLE (by decide) (Fin.natAdd 7 r)
def scanBank (r : Fin 9) : Fin 34 := Fin.natAdd 25 r

private theorem runBank_injective : Function.Injective runBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem scanBank_injective : Function.Injective scanBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

abbrev scursor := scanBank ColumnRunsRAM.cursor
abbrev slimit := scanBank ColumnRunsRAM.limit
abbrev ssource := scanBank ColumnRunsRAM.source
abbrev sdivisor := scanBank ColumnRunsRAM.divisor
abbrev sexpected := scanBank ColumnRunsRAM.expected
abbrev ssentinel := scanBank ColumnRunsRAM.sentinel
abbrev sone := scanBank ColumnRunsRAM.one

abbrev rheight := runBank RunTurnsRAM.height
abbrev rfirstRow := runBank RunTurnsRAM.firstRow
abbrev rmask := runBank RunTurnsRAM.mask
abbrev rcols := runBank RunTurnsRAM.cols
abbrev rinput := runBank RunTurnsRAM.input
abbrev rcount := runBank RunTurnsRAM.count
abbrev dest := runBank RunTurnsRAM.dest

def initScan : Code .standard 34 := ram[
  scursor ← #0;
  slimit ← limit - cursor;
  ssource ← source + cursor;
  sdivisor ← cols;
  sexpected ← *ssource;
  sexpected ← sexpected / cols;
  ssentinel ← sentinel;
  sone ← #1 ]

def initRun : Code .standard 34 := ram[
  rheight ← height;
  rfirstRow ← firstRow;
  rmask ← sexpected;
  rcols ← cols;
  rinput ← ssource;
  rcount ← scursor;
  cursor ← cursor + scursor ]

def step (w : List (Move 2)) : Code .standard 34 :=
  .seq initScan (.seq (ColumnRunsRAM.code.rename scanBank)
    (.seq initRun ((RunTurnsRAM.templateCode w).rename runBank)))

def code (w : List (Move 2)) : Code .standard 34 := .loop (.lt cursor limit) (step w)

def runLayout (l : Layout) (start : ℕ) (r : Run) : RunTurnsRAM.Layout :=
  ⟨l.height, l.firstRow, r.first / l.cols, l.cols, start, r.records.length⟩

def outputWords (l : Layout) (w : List (Move 2)) (rs : List Run) : List ℕ :=
  rs.flatMap fun r => RunTurnsRAM.templateWords (runLayout l 0 r) r.records w

def room (l : Layout) (w : List (Move 2)) (rs : List Run) : ℕ :=
  (rs.map fun r => w.length * RunTurnsRAM.rooms (runLayout l 0 r)).sum

def budget (l : Layout) (w : List (Move 2)) (rs : List Run) : ℕ :=
  2 + (rs.map fun r => 24 + 7 * r.records.length +
    w.length * RunTurnsRAM.turnCost (runLayout l 0 r)).sum

def Registers (l : Layout) (x : Data 34) : Prop :=
  x.regs height = l.height ∧ x.regs firstRow = l.firstRow ∧ x.regs cols = l.cols ∧
  x.regs source = l.source ∧ x.regs limit = l.limit ∧ x.regs sentinel = l.sentinel

structure FitsLayout (W : ℕ) (l : Layout) : Prop where
  columns : 0 < l.cols
  inputEnd : Fits W (l.source + l.limit)
  rowMove : Fits W (18 * (l.firstRow + l.height + 1))
  colMove : Fits W (18 * (l.cols + 1))
  sentinel : Fits W l.sentinel

private theorem registers_of_eq {l : Layout} {x y : Data 34} (hx : Registers l x)
    (h : ∀ j : Fin 34, 0 < j.val → j.val < 7 → y.regs j = x.regs j) : Registers l y := by
  exact ⟨(h height (by decide) (by decide)).trans hx.1,
    (h firstRow (by decide) (by decide)).trans hx.2.1,
    (h cols (by decide) (by decide)).trans hx.2.2.1,
    (h source (by decide) (by decide)).trans hx.2.2.2.1,
    (h limit (by decide) (by decide)).trans hx.2.2.2.2.1,
    (h sentinel (by decide) (by decide)).trans hx.2.2.2.2.2⟩

private theorem low_scan_frame (j : Fin 34) (hj : j.val < 25) (i : Fin 9) : scanBank i ≠ j := by
  intro h
  have hh := congrArg Fin.val h
  change 25 + i.val = j.val at hh
  omega

private theorem low_run_frame (j : Fin 34) (hj : j.val < 7) (i : Fin 18) : runBank i ≠ j := by
  intro h
  have hh := congrArg Fin.val h
  change 7 + i.val = j.val at hh
  omega

theorem stepWords (l : Layout) (w : List (Move 2)) (r : Run) (rs : List Run) :
    outputWords l w (r :: rs) =
      RunTurnsRAM.templateWords (runLayout l 0 r) r.records w ++ outputWords l w rs := rfl

theorem outputWords_length_le (l : Layout) (w : List (Move 2)) (rs : List Run) :
    (outputWords l w rs).length ≤ room l w rs := by
  induction rs with
  | nil => simp [outputWords, room]
  | cons r rs ih =>
    rw [stepWords, List.length_append]
    exact Nat.add_le_add (RunTurnsRAM.templateWords_length_le _ _ _ rfl) ih


private theorem step_exec {W c out : ℕ} (l : Layout) (w : List (Move 2)) (x : Data 34)
    (r : Run) (rs : List Run) (hr : Registers l x)
    (hc : x.regs cursor = c) (hd : x.regs dest = out)
    (hlen : c + ((r :: rs).flatMap Run.records).length = l.limit)
    (hkeys : Block.HoldsList (l.source + c) ((r :: rs).flatMap Run.records) x.mem)
    (hb : FitsLayout W l) (hdis : l.source + l.limit ≤ out)
    (hfit : Fits W (out + w.length * RunTurnsRAM.rooms (runLayout l 0 r)))
    (hsizes : ∀ a ∈ (r :: rs).flatMap Run.records, a / l.cols < l.sentinel)
    (hhom : ∀ t ∈ r :: rs, ∀ a ∈ t.records, a / l.cols = t.first / l.cols)
    (horder : (r :: rs).Pairwise (fun s t => s.first / l.cols < t.first / l.cols)) :
    ∃ y, ExecWithin W (step w) x y
      (22 + 7 * r.records.length + w.length * RunTurnsRAM.turnCost (runLayout l 0 r)) ∧
      Registers l y ∧ y.regs cursor = c + r.records.length ∧
      y.regs dest = out + (outputWords l w [r]).length ∧
      Block.HoldsList out (outputWords l w [r]) y.mem ∧
      ∀ a, a < out ∨ out + (outputWords l w [r]).length ≤ a → y.mem a = x.mem a := by
  let keys := (r :: rs).flatMap Run.records
  let start := l.source + c
  let finish := r.records.length
  let active := r.first / l.cols
  let rest := rs.flatMap Run.records
  have hcount : keys.length = finish + rest.length := by simp [keys, finish, rest]
  change c + keys.length = l.limit at hlen
  change Block.HoldsList start (r.records ++ rest) x.mem at hkeys
  obtain ⟨hfirst, hrest⟩ := Block.holdsList_append_iff.mp hkeys
  have hread : x.mem start = r.first := by
    simpa [Run.records] using hfirst.get 0 (by simp [Run.records])
  have hnonempty : 0 < finish := by simp [finish, Run.records]
  have ha : Fits W start := hb.inputEnd.of_le (by dsimp [start]; omega)
  have hlimit : Fits W keys.length := hb.inputEnd.of_le (by omega)
  have hfitInput : Fits W (start + keys.length) := hb.inputEnd.of_le (by dsimp [start]; omega)
  have hfinish : Fits W (c + finish) := hb.inputEnd.of_le (by omega)
  have h18 : Fits W 18 := hb.colMove.of_le (by omega)
  have h0 : Fits W 0 := h18.of_le (by decide)
  have h1 : Fits W 1 := h18.of_le (by decide)
  have ha_lt : active < l.sentinel := hsizes r.first (by simp [Run.records])
  have hmfit : Fits W active := hb.sentinel.of_le ha_lt.le
  have hdecr : l.limit - c = keys.length := by omega
  obtain ⟨rh, rb, rc, rin, rlim, rstop⟩ := hr
  let u := (x.set scursor 0).set slimit keys.length |>.set ssource start |>.set sdivisor l.cols
    |>.set sexpected r.first |>.set sexpected active |>.set ssentinel l.sentinel |>.set sone 1
  have hu : ExecWithin W initScan x u 8 := by
    unfold initScan
    ram_eval [u, rlim, rin, rstop, rc, hc, hdecr, ha, hlimit, hmfit, h0, h1, hread, active, start]
  have hscan : ColumnRunsRAM.Registers (u.comap scanBank) keys.length start l.cols active l.sentinel :=
    ⟨by simp +decide [u, Data.comap, scanBank], by simp +decide [u, Data.comap, scanBank],
      by simp +decide [u, Data.comap, scanBank], by simp +decide [u, Data.comap, scanBank],
      by simp +decide [u, Data.comap, scanBank], by simp +decide [u, Data.comap, scanBank]⟩
  have hmf (i : ℕ) (hi : i < keys.length) : Fits W ((u.comap scanBank).mem (start + i) / l.cols) := by
    change Fits W (x.mem (start + i) / l.cols)
    have he := hkeys.get i hi
    rw [he]
    exact hb.sentinel.of_le (hsizes _ (List.getElem_mem hi)).le
  have hsame (i : ℕ) (_ : 0 ≤ i) (hi : i < finish) : (u.comap scanBank).mem (start + i) / l.cols = active := by
    change x.mem (start + i) / l.cols = active
    rw [hfirst.get i hi]
    exact hhom r (by simp) _ (List.getElem_mem hi)
  have hnext (hi : finish < keys.length) : (u.comap scanBank).mem (start + finish) / l.cols ≠ active := by
    change x.mem (start + finish) / l.cols ≠ active
    cases hrs : rs with
    | nil => simp [rest, hrs, hcount] at hi
    | cons s ss =>
      have hget : x.mem (start + finish) = s.first := by
        change Block.HoldsList (start + finish) (rs.flatMap Run.records) x.mem at hrest
        rw [hrs, List.flatMap_cons] at hrest
        have haux := (Block.holdsList_append_iff.mp hrest).1
        simpa [Run.records, finish] using haux.get 0 (by simp [Run.records])
      rw [hget]
      exact ne_of_gt ((List.pairwise_cons.mp horder).1 s (by simp [hrs]))
  obtain ⟨v, hv, ⟨hscan', hvmem, hvcursor⟩, hvframe⟩ :=
    ExecWithin.rename_post scanBank_injective (ColumnRunsRAM.exec (u.comap scanBank) hscan
      (by simp +decide [u, Data.comap, scanBank]) (Nat.zero_le finish) (by omega)
      hfitInput (ne_of_gt ha_lt) hmf hsame hnext)
  change v.regs scursor = finish at hvcursor
  have hvs : v.regs ssource = start := hscan'.input
  have hve : v.regs sexpected = active := hscan'.wanted
  change v.mem = x.mem at hvmem
  have hvkeep (j : Fin 34) (hj : j.val < 25) : v.regs j = x.regs j := by
    rw [hvframe j (low_scan_frame j hj)]
    fin_cases j <;> simp +decide [u] at hj ⊢
  have hvh := (hvkeep height (by decide)).trans rh
  have hvb := (hvkeep firstRow (by decide)).trans rb
  have hvc := (hvkeep cols (by decide)).trans rc
  have hvpos := (hvkeep cursor (by decide)).trans hc
  let z := (v.set rheight l.height).set rfirstRow l.firstRow |>.set rmask active
    |>.set rcols l.cols |>.set rinput start |>.set rcount finish |>.set cursor (c + finish)
  have hz : ExecWithin W initRun v z 7 := by
    unfold initRun
    ram_eval [z, hvh, hvb, hvc, hvpos, hvs, hve, hvcursor, hfinish]
  let run := runLayout l start r
  have hrun : RunTurnsRAM.Registers run (z.comap runBank) := by
    exact ⟨by simp +decide [z, Data.comap, runBank, run, runLayout],
      by simp +decide [z, Data.comap, runBank, run, runLayout],
      by simp +decide [z, Data.comap, runBank, run, runLayout, active],
      by simp +decide [z, Data.comap, runBank, run, runLayout],
      by simp +decide [z, Data.comap, runBank, run, runLayout],
      by simp +decide [z, Data.comap, runBank, run, runLayout, finish]⟩
  have hzd : (z.comap runBank).regs RunTurnsRAM.dest = out := by
    change z.regs dest = out
    simpa +decide [z] using (hvkeep dest (by decide)).trans hd
  have hzk : Block.HoldsList run.input r.records (z.comap runBank).mem := by
    change Block.HoldsList start r.records v.mem
    rw [hvmem]
    exact hfirst
  have hsep : run.input + run.count ≤ out := by
    change l.source + c + finish ≤ out
    omega
  have hrunFit : RunTurnsRAM.FitsLayout W run :=
    ⟨hb.columns, hb.rowMove, hb.colMove, hmfit⟩
  obtain ⟨y, hy, ⟨_, hdest, hstore, hframe⟩, hyframe⟩ :=
    ExecWithin.rename_post runBank_injective
      (RunTurnsRAM.template_exec run (z.comap runBank) r.records w hrun hzd rfl
        hzk hsep hfit hrunFit)
  have hykeep (j : Fin 34) (hj : 0 < j.val) (hj' : j.val < 7) : y.regs j = x.regs j := by
    rw [hyframe j (low_run_frame j hj')]
    have hh : z.regs j = v.regs j := by
      fin_cases j <;> simp +decide [z] at hj hj' ⊢
    exact hh.trans (hvkeep j (by omega))
  have hcursor : y.regs cursor = c + finish := by
    rw [hyframe cursor (low_run_frame cursor (by decide))]
    simp [z]
  have hvalues : outputWords l w [r] = RunTurnsRAM.templateWords run r.records w := by
    simp only [outputWords, List.flatMap_singleton]
    rfl
  refine ⟨y, ?_, registers_of_eq ⟨rh, rb, rc, rin, rlim, rstop⟩ hykeep, hcursor, ?_, ?_, ?_⟩
  · have he := hu.seq (hv.seq (hz.seq hy))
    have he' : ExecWithin W (step w) x y
        (8 + ((7 * (finish - 0) + 6) + (7 + (w.length * RunTurnsRAM.turnCost run + 1)))) := he
    apply he'.mono
    change _ ≤ 22 + 7 * finish + w.length * RunTurnsRAM.turnCost run
    omega
  · rw [hvalues]
    exact hdest
  · rw [hvalues]
    exact hstore
  · intro a ha'
    rw [hvalues] at ha'
    exact (hframe a ha').trans (congrFun hvmem a)

private theorem loop_exec {W c out : ℕ} (l : Layout) (w : List (Move 2)) (x : Data 34)
    (rs : List Run) (hr : Registers l x) (hc : x.regs cursor = c) (hd : x.regs dest = out)
    (hlen : c + (rs.flatMap Run.records).length = l.limit)
    (hkeys : Block.HoldsList (l.source + c) (rs.flatMap Run.records) x.mem)
    (hb : FitsLayout W l) (hdis : l.source + l.limit ≤ out)
    (hfit : Fits W (out + room l w rs))
    (hsizes : ∀ a ∈ rs.flatMap Run.records, a / l.cols < l.sentinel)
    (hhom : ∀ t ∈ rs, ∀ a ∈ t.records, a / l.cols = t.first / l.cols)
    (horder : rs.Pairwise (fun s t => s.first / l.cols < t.first / l.cols)) :
    ∃ y, ExecWithin W (code w) x y (budget l w rs) ∧
      Registers l y ∧ y.regs cursor = l.limit ∧
      y.regs dest = out + (outputWords l w rs).length ∧
      Block.HoldsList out (outputWords l w rs) y.mem ∧
      ∀ a, a < out ∨ out + (outputWords l w rs).length ≤ a → y.mem a = x.mem a := by
  induction rs generalizing x c out with
  | nil =>
    have hlim : c = l.limit := by simpa using hlen
    have hguard : ¬(Cond.lt cursor limit).Holds x := by simp [hc, hlim, hr.2.2.2.2.1]
    refine ⟨x, ?_, hr, hc.trans hlim, by simpa [outputWords] using hd, Block.holdsList_nil _ _, fun _ _ => rfl⟩
    simpa [code, budget] using (ExecWithin.loop_exit (body := step w) hguard : ExecWithin W _ x x 2)
  | cons r rs ih =>
    let vals := RunTurnsRAM.templateWords (runLayout l 0 r) r.records w
    have hvalsEq : outputWords l w [r] = vals := by simp [outputWords, vals]
    let tailVals := outputWords l w rs
    let used := w.length * RunTurnsRAM.rooms (runLayout l 0 r)
    let next := c + r.records.length
    have hroom : room l w (r :: rs) = used + room l w rs := rfl
    have hl : next + (rs.flatMap Run.records).length = l.limit := by
      simpa only [next, List.flatMap_cons, List.length_append, Nat.add_assoc] using hlen
    have hbnd : Fits W (out + used) := hfit.of_le (by rw [hroom]; omega)
    obtain ⟨u, hu, hur, hcur, hdest, hvals, hframe⟩ :=
      step_exec l w x r rs hr hc hd hlen hkeys hb hdis hbnd hsizes hhom horder
    rw [hvalsEq] at hdest hvals hframe
    have hlenV : vals.length ≤ used := RunTurnsRAM.templateWords_length_le _ _ _ rfl
    have hs : Block.HoldsList (l.source + next) (rs.flatMap Run.records) x.mem := by
      have hk : Block.HoldsList (l.source + c) (r.records ++ rs.flatMap Run.records) x.mem := hkeys
      simpa only [next, Nat.add_assoc] using (Block.holdsList_append_iff.mp hk).2
    have hsu : Block.HoldsList (l.source + next) (rs.flatMap Run.records) u.mem := by
      apply hs.frame
      intro a _ h
      apply hframe
      left
      omega
    have hfit' : Fits W (out + vals.length + room l w rs) := hfit.of_le (by rw [hroom]; omega)
    obtain ⟨y, hy, hyr, hiy, hypos, hystore, hyframe⟩ :=
      ih u hur hcur hdest hl hsu (by omega) hfit'
        (fun a ha => hsizes a (by simp [ha]))
        (fun s hs => hhom s (by simp [hs])) (List.pairwise_cons.mp horder).2
    have hp : outputWords l w (r :: rs) = vals ++ tailVals := stepWords ..
    have hguard : (Cond.lt cursor limit).Holds x := by
      simp only [Cond.holds_lt, hc, hr.2.2.2.2.1]
      have : 0 < r.records.length := by simp [Run.records]
      dsimp [next] at hl
      omega
    have he : ExecWithin W (code w) x y (budget l w (r :: rs)) :=
      (ExecWithin.loop_iter hguard hu hy).mono (by simp [budget]; omega)
    have hpres : Block.HoldsList out vals y.mem := hvals.frame (fun a _ h => hyframe a (Or.inl h))
    refine ⟨y, he, hyr, hiy, ?_, ?_, ?_⟩
    · simpa only [hp, List.length_append, Nat.add_assoc] using hypos
    · rw [hp]
      exact hpres.append hystore
    · intro a ha
      simp only [hp, List.length_append, ← Nat.add_assoc] at ha
      change ∀ a, a < out + vals.length ∨ out + vals.length + tailVals.length ≤ a → y.mem a = u.mem a at hyframe
      calc
        _ = u.mem a := hyframe a (by rcases ha with ha | ha; exact Or.inl (by omega); exact Or.inr ha)
        _ = x.mem a := hframe a (by rcases ha with ha | ha; exact Or.inl ha; exact Or.inr (by omega))

/-- The native scan emits the full word for a sorted strip, using the
records in place and writing exactly the compact encoded output. -/
theorem exec {W out : ℕ} (l : Layout) (w : List (Move 2)) (x : Data 34)
    (keys : List ℕ) (hr : Registers l x) (hc : x.regs cursor = 0) (hd : x.regs dest = out)
    (hl : keys.length = l.limit) (hkeys : Block.HoldsList l.source keys x.mem)
    (hs : keys.Pairwise (· ≤ ·)) (hsizes : ∀ a ∈ keys, a / l.cols < l.sentinel)
    (hb : FitsLayout W l) (hdis : l.source + l.limit ≤ out)
    (hfit : Fits W (out + room l w (runs l.cols keys))) :
    let words := outputWords l w (runs l.cols keys)
    ∃ y, ExecWithin W (code w) x y (budget l w (runs l.cols keys)) ∧
      Registers l y ∧ y.regs cursor = l.limit ∧ y.regs dest = out + words.length ∧
      Block.HoldsList out words y.mem ∧
      ∀ a, a < out ∨ out + words.length ≤ a → y.mem a = x.mem a := by
  refine loop_exec l w x (runs l.cols keys) hr hc hd
    (by simpa only [runs_flatten, Nat.zero_add] using hl)
    (by simpa only [runs_flatten, Nat.add_zero] using hkeys) hb hdis hfit
    (by simpa only [runs_flatten] using hsizes) ?_ (runs_masks_increasing _ _ hs)
  intro r hr a ha
  exact runs_homogeneous hr ha

private theorem room_eq (l : Layout) (w : List (Move 2)) (rs : List Run) :
    room l w rs = w.length * ((l.height + 1) * rs.length + (rs.flatMap Run.records).length) := by
  induction rs with
  | nil => simp [room]
  | cons r rs ih =>
    have he : room l w (r :: rs) = w.length * RunTurnsRAM.rooms (runLayout l 0 r) + room l w rs := rfl
    rw [he, ih]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    simp only [RunTurnsRAM.rooms, runLayout]
    ring

private theorem budget_eq (l : Layout) (w : List (Move 2)) (rs : List Run) :
    budget l w rs = 2 + (24 + w.length * (13 * l.height + 12)) * rs.length +
      (7 + 11 * w.length) * (rs.flatMap Run.records).length := by
  induction rs with
  | nil => simp [budget]
  | cons r rs ih =>
    have he : budget l w (r :: rs) =
        (24 + 7 * r.records.length + w.length * RunTurnsRAM.turnCost (runLayout l 0 r)) +
        budget l w rs := by simp [budget]; omega
    rw [he, ih]
    simp only [RunTurnsRAM.turnCost, runLayout, List.length_cons, List.flatMap_cons, List.length_append]
    ring

/-- Storage for a strip's encoded moves is linear in the number of cells. -/
theorem room_le (l : Layout) (w : List (Move 2)) (keys : List ℕ) :
    room l w (runs l.cols keys) ≤ w.length * ((l.height + 2) * keys.length) := by
  rw [room_eq, runs_flatten]
  have h := Nat.mul_le_mul_left (l.height + 1) (runs_length_le l.cols keys)
  exact Nat.mul_le_mul_left w.length ((Nat.add_le_add_right h _).trans_eq (by ring))

/-- The running time of emitting all turns is linear in the strip's cells. -/
theorem budget_le_of_length (l : Layout) (w : List (Move 2)) (keys : List ℕ) {cap : ℕ} (hw : w.length ≤ cap) :
    budget l w (runs l.cols keys) ≤ (31 + 23 * cap + 13 * cap * l.height) * keys.length + 2 := by
  rw [budget_eq, runs_flatten]
  have h₁ : (24 + w.length * (13 * l.height + 12)) * (runs l.cols keys).length ≤
      (24 + cap * (13 * l.height + 12)) * keys.length := by
    gcongr
    exact runs_length_le _ _
  have h₂ : (7 + 11 * w.length) * keys.length ≤ (7 + 11 * cap) * keys.length := by
    gcongr
  calc
    _ ≤ 2 + (24 + cap * (13 * l.height + 12)) * keys.length + (7 + 11 * cap) * keys.length :=
      Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂
    _ = _ := by ring

theorem budget_le (l : Layout) (w : List (Move 2)) (keys : List ℕ) (hw : w.length ≤ 40) :
    budget l w (runs l.cols keys) ≤ (951 + 520 * l.height) * keys.length + 2 :=
  budget_le_of_length l w keys hw

end Rubik.Cube.StripTurnsRAM
