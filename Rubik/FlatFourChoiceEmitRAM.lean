module

public import Rubik.FlatFourChoiceMovePlan
public import Rubik.FlatFourChoiceCoreRAM
import CslibFrontier.Computability.WordRAM.Call
import all Rubik.FlatTernaryStageRAM
import all Rubik.FlatFourChoiceBudget
import Mathlib.Tactic

/-! Assemble the preparation word, the three grouped passes, and the
intermediate row adjustment. The subprograms share one output cursor. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.EmitRAM

open Cslib.WordRAM GroupedRAM

abbrev dest : Fin 228 := 227

def wire {r off : ℕ} (h : off + r ≤ 227) (d : Fin r) (i : Fin r) : Fin 228 :=
  if i = d then dest else ⟨off + i.val, by have := i.isLt; omega⟩

private theorem wire_inj {r off : ℕ} (h : off + r ≤ 227) (d : Fin r) :
    Function.Injective (wire h d) := by
  intro a b he
  by_cases ha : a = d <;> by_cases hb : b = d
  · exact ha.trans hb.symm
  · have hv := congrArg Fin.val he
    simp only [wire, ha, hb, ite_true, ite_false, dest] at hv
    have := b.isLt
    omega
  · have hv := congrArg Fin.val he
    simp only [wire, ha, hb, ite_true, ite_false, dest] at hv
    have := a.isLt
    omega
  · have hv := congrArg Fin.val he
    simp only [wire, ha, hb, ite_false] at hv
    exact Fin.ext (Nat.add_left_cancel hv)

@[simp] private theorem wire_dest {r off : ℕ} (h : off + r ≤ 227) (d : Fin r) :
    wire h d d = dest := by simp [wire]

private theorem wire_other {r off : ℕ} (h : off + r ≤ 227) (d i : Fin r) (hi : i ≠ d) :
    (wire h d i).val = off + i.val := by simp [wire, hi]

def prepBank := wire (r := 16) (off := 0) (by decide) Rubik.Flat.Ternary.MoveScanPass.dest
def firstBank := wire (r := 65) (off := 16) (by decide) StageRAM.output
def lowBank := wire (r := 65) (off := 81) (by decide) StageRAM.output
def midBank := wire (r := 16) (off := 146) (by decide) Rubik.Flat.Ternary.MoveScanPass.dest
def highBank := wire (r := 65) (off := 162) (by decide) StageRAM.output

def code : Code .standard 228 :=
  .seq (Rubik.Flat.Ternary.MoveScanPass.code.rename prepBank)
    (.seq ((StageRAM.code false).rename firstBank)
      (.seq ((StageRAM.code false).rename lowBank)
        (.seq (Rubik.Flat.Ternary.MoveScanPass.code.rename midBank) ((StageRAM.code true).rename highBank))))

def Keeps (start : ℕ) (initial state : Data 228) : Prop :=
  ∀ i : Fin 228, start ≤ i.val → i ≠ dest → state.regs i = initial.regs i

def MemoryFrame (scratch out p : ℕ) (a : ℕ) : Prop := a < scratch ∨ (out ≤ a ∧ a < p)

/-- One callee appends its move word and leaves the registers and memory
needed by the later callees intact. -/
def Appends (W scratch out lo hi : ℕ) (initial : Data 228) (program : Code .standard 228)
    (word : List ℕ) (time room : ℕ) : Prop :=
  word.length ≤ room ∧
  ∀ (x : Data 228) (p : ℕ), Keeps lo initial x →
    (∀ a < scratch, x.mem a = initial.mem a) → x.regs dest = p →
    out ≤ p → Fits W (p + room) →
    ∃ y, ExecWithin W program x y time ∧ Keeps hi initial y ∧
      y.regs dest = p + word.length ∧ Block.HoldsList p word y.mem ∧
      ∀ a, MemoryFrame scratch out p a → y.mem a = x.mem a

theorem Appends.seq {W scratch out lo mid hi : ℕ} {initial : Data 228}
    {a b : Code .standard 228} {v w : List ℕ} {t s vroom wroom : ℕ}
    (ha : Appends W scratch out lo mid initial a v t vroom)
    (hb : Appends W scratch out mid hi initial b w s wroom) :
    Appends W scratch out lo hi initial (.seq a b) (v ++ w) (t + s) (vroom + wroom) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add ha.1 hb.1, ?_⟩
  intro x p hx hm hp hbase hf
  obtain ⟨y, hy, hyr, hd, hv, hyMem⟩ := ha.2 x p hx hm hp hbase (hf.of_le (by omega))
  obtain ⟨z, hz, hzr, hdest, hw, hzMem⟩ := hb.2 y (p + v.length) hyr
    (fun a ha => (hyMem a (.inl ha)).trans (hm a ha)) hd (by omega) (hf.of_le (by have := ha.1; omega))
  have hprev : Block.HoldsList p v z.mem := hv.frame (fun a ha hb => hzMem a (.inr ⟨by omega, hb⟩))
  refine ⟨z, hy.seq hz, hzr, by simpa [Nat.add_assoc] using hdest, hprev.append hw, ?_⟩
  intro a ha
  have hb : MemoryFrame scratch out (p + v.length) a := by
    rcases ha with ha | ⟨ha, ha'⟩
    · exact .inl ha
    · exact .inr ⟨ha, by omega⟩
  exact (hzMem a hb).trans (hyMem a ha)

private theorem regs_before {r off : ℕ} {initial x : Data 228} {h : off + r ≤ 227}
    (d i : Fin r) (hne : i ≠ d) (hx : Keeps off initial x) :
    (x.comap (wire h d)).regs i = (initial.comap (wire h d)).regs i := by
  apply hx
  · rw [wire_other h d i hne]; omega
  · intro he
    have hv := congrArg Fin.val he
    rw [wire_other h d _ hne] at hv
    change off + i.val = 227 at hv
    have := i.isLt
    omega

private theorem regs_after {r off : ℕ} {initial x y : Data 228} {h : off + r ≤ 227}
    (d : Fin r) (hx : Keeps off initial x)
    (hy : ∀ i, (∀ j, wire h d j ≠ i) → y.regs i = x.regs i) :
    Keeps (off + r) initial y := by
  intro i hi hi'
  refine (hy i ?_).trans (hx i (by omega) hi')
  intro j he
  by_cases hj : j = d
  · subst j
    exact hi' ((wire_dest h d).symm.trans he).symm
  · have hv := congrArg Fin.val he
    rw [wire_other h d _ hj] at hv
    have := j.isLt
    omega


structure ScanInput {m : ℕ} (W scratch base u : ℕ) (l : MovePlan.Layout)
    (plan : List MovePlan.Scan) (pick : Fin m → Fin 12) (x : Data 16) : Prop where
  memory : MovePlan.Memory l u pick x.mem
  picks : l.picks + m ≤ scratch
  parity : l.parity + m ≤ scratch
  zero : l.zero < scratch
  addresses : ∀ i < plan.length, Fits W (Rubik.Flat.Ternary.MoveScanRAM.moveAt (MovePlan.layoutAt m l plan i) m)
  headersBelow : base + plan.length * 8 ≤ scratch
  headers : ∀ i < plan.length, Block.HoldsList (base + i * 8)
    ((Rubik.Flat.Ternary.MoveScanPass.fields (MovePlan.layoutAt m l plan i)).map Prod.snd) x.mem
  start : x.regs Rubik.Flat.Ternary.MoveScanPass.cursor = base
  finish : x.regs Rubik.Flat.Ternary.MoveScanPass.stop = base + plan.length * 8
  increment : x.regs Rubik.Flat.Ternary.MoveScanPass.unit = 1

private theorem scan_length (m : ℕ) (l : MovePlan.Layout) (plan : List MovePlan.Scan) (i : ℕ) :
    (MovePlan.layoutAt m l plan i).length = m := by
  unfold MovePlan.layoutAt
  cases (plan[i]?.getD .middle) <;> rfl

private theorem emit_scan {W scratch out off base m u : ℕ} (initial : Data 228)
    (hf : off + 16 ≤ 227) (l : MovePlan.Layout) (plan : List MovePlan.Scan)
    (pick : Fin m → Fin 12)
    (h : ScanInput W scratch base u l plan pick (initial.comap (wire hf Rubik.Flat.Ternary.MoveScanPass.dest)))
    (hout : scratch ≤ out) :
    Appends W scratch out off (off + 16) initial (Rubik.Flat.Ternary.MoveScanPass.code.rename (wire hf Rubik.Flat.Ternary.MoveScanPass.dest))
      ((MovePlan.planMoves pick u plan).map encodeMove) ((11 * m + 21) * plan.length + 2) (plan.length * m) := by
  refine ⟨by rw [List.length_map]; apply MovePlan.planMoves_length, ?_⟩
  intro x p hx hm hp ho hfit
  let bank := wire hf Rubik.Flat.Ternary.MoveScanPass.dest
  have hbelow : scratch ≤ p := hout.trans ho
  have hheader (i : ℕ) (hi : i < plan.length) : Block.HoldsList (base + i * 8)
      ((Rubik.Flat.Ternary.MoveScanPass.fields (MovePlan.layoutAt m l plan i)).map Prod.snd) x.mem := by
    apply (h.headers i hi).frame
    intro a _ ha
    change a < base + i * 8 + 8 at ha
    exact hm a (by have := h.headersBelow; omega)
  have hmem : MovePlan.Memory l u pick x.mem :=
    ⟨fun i => (hm _ (by have := h.picks; have := i.isLt; omega)).trans (h.memory.picks i),
      fun i => (hm _ (by have := h.parity; have := i.isLt; omega)).trans (h.memory.parity i),
      (hm _ h.zero).trans h.memory.zero⟩
  have hsrc (i : ℕ) (_ : i < plan.length) (j : ℕ) (hj : j < (MovePlan.layoutAt m l plan i).length) :
      Rubik.Flat.Ternary.MoveScanRAM.sourceAt (MovePlan.layoutAt m l plan i) j < p := by
    rw [scan_length] at hj
    unfold MovePlan.layoutAt Rubik.Flat.Ternary.MoveScanRAM.sourceAt
    cases (plan[i]?.getD .middle)
    · have := h.picks
      change l.picks + j * 1 < p
      omega
    · simpa [MovePlan.scanLayout] using h.zero.trans_le hbelow
    · have := h.parity
      change l.parity + j * 1 < p
      omega
  have ho' : (x.comap bank).regs Rubik.Flat.Ternary.MoveScanPass.dest = p := by
    simpa only [Data.comap_regs, bank, wire_dest] using hp
  obtain ⟨y, hy, ⟨hyDest, hyWord, hyMem⟩, hyReg⟩ := ExecWithin.rename_post (wire_inj hf _)
    (Rubik.Flat.Ternary.MoveScanPass.exec (MovePlan.layoutAt m l plan) (x.comap bank)
      (fun i _ => (scan_length ..).le) hsrc
      (fun i hi => by rw [scan_length]; exact h.addresses i hi)
      (h.headersBelow.trans hbelow) hfit hheader
      ((regs_before _ _ (by decide) hx).trans h.start)
      ((regs_before _ _ (by decide) hx).trans h.finish)
      ((regs_before _ _ (by decide) hx).trans h.increment) ho')
  have he := MovePlan.words_match l pick x.mem hmem plan
  simp only [Data.comap_mem, Data.comap_regs, bank, wire_dest] at hyDest hyWord
  rw [he] at hyDest hyWord
  exact ⟨y, hy, regs_after _ hx hyReg, hyDest, hyWord, fun a ha => hyMem a
    (ha.elim (fun h => h.trans_le hbelow) (fun h => h.2))⟩


structure StageInput {m : ℕ} (W w planes scratch base : ℕ) (p : Fin 3)
    (hit : Fin m → Fin m → Fin 4) (x : Data 65) : Prop where
  plane : StageRAM.PlaneExact planes p hit x.mem
  fits : ∀ i < Sparse.oddStripCount m w,
    StageRAM.FitsStrip W (StageRAM.layout m w i planes scratch p) x.mem
  headersBelow : base + Sparse.oddStripCount m w * 17 ≤ scratch
  headers : ∀ i < Sparse.oddStripCount m w, Block.HoldsList (base + i * 17)
    ((StageRAM.fields (StageRAM.layout m w i planes scratch p)).map Prod.snd) x.mem
  inputBelow : ∀ a b : Fin m, ∀ c : Fin 2, Rubik.Flat.Ternary.PlanesRAM.slot planes (p, c) a b < scratch
  start : x.regs StageRAM.descriptor = base
  finish : x.regs StageRAM.descriptorEnd = base + Sparse.oddStripCount m w * 17
  increment : x.regs StageRAM.one = 1

private theorem stage_room {m w planes scratch : ℕ} (p : Fin 3) (hw : 0 < w) (hw' : w ≤ m) :
    StageRAM.roomPrefix (fun t => StageRAM.layout m w t planes scratch p) (Sparse.oddStripCount m w) ≤
      36 * m ^ 2 := by
  let n := Sparse.oddStripCount m w
  have hh := strip_count_mul_width_le hw'
  have hb (i : ℕ) : StageRAM.room (StageRAM.layout m w i planes scratch p) ≤ 12 * (w * m) := by
    have hu := StageRAM.height_le m w i
    have hv : StageRAM.height m w i * 2 + 2 ≤ 4 * w := by omega
    unfold StageRAM.room
    change 3 * ((StageRAM.height m w i * 2 + 2) * m) ≤ _
    calc
      _ ≤ 3 * ((4 * w) * m) := by gcongr
      _ = _ := by ring
  have h := List.sum_le_length_nsmul ((List.range n).map
    (fun t => StageRAM.room (StageRAM.layout m w t planes scratch p))) (12 * (w * m)) (by
      intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact hb i)
  calc
    _ ≤ n * (12 * (w * m)) := by simpa [StageRAM.roomPrefix, n, nsmul_eq_mul] using h
    _ = (12 * m) * (n * w) := by ring
    _ ≤ (12 * m) * (3 * m) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

private theorem emit_stage {W m w planes scratch out off base : ℕ} (initial : Data 228)
    (hf : off + 65 ≤ 227) (p : Fin 3) (side : Bool) (hit : Fin m → Fin m → Fin 4)
    (hm : 0 < m) (hw : 0 < w) (hw' : w ≤ m) (hb : m.log2 + 1 ≤ 2 * w)
    (h : StageInput W w planes scratch base p hit (initial.comap (wire hf StageRAM.output)))
    (hout : scratch + 2 * m ≤ out) :
    Appends W scratch out off (off + 65) initial ((StageRAM.code side).rename (wire hf StageRAM.output))
      ((StageRAM.stageMoves hm hw hit side).map encodeMove) (1221 * m ^ 2 + 2) (36 * m ^ 2) := by
  let n := Sparse.oddStripCount m w
  let layouts t := StageRAM.layout m w t planes scratch p
  let bank := wire hf StageRAM.output
  have hroom : StageRAM.roomPrefix layouts n ≤ 36 * m ^ 2 := stage_room p hw hw'
  refine ⟨?_, ?_⟩
  · rw [← StageRAM.stageWords_match (scratch := scratch) hm hw p hit _ side h.plane]
    exact (StageRAM.prefix_length_le ..).trans hroom
  intro x atOut hx hm' hp ho hfit
  have hbelow : scratch + 2 * m ≤ atOut := hout.trans ho
  have hplane : StageRAM.PlaneExact planes p hit x.mem := fun i j c =>
    (hm' _ (h.inputBelow i j c)).trans (h.plane i j c)
  have hheaders (i : ℕ) (hi : i < n) : Block.HoldsList (base + i * 17)
      ((StageRAM.fields (layouts i)).map Prod.snd) x.mem := by
    apply (h.headers i hi).frame
    intro a _ ha
    change a < base + i * 17 + 17 at ha
    have hb := h.headersBelow
    exact hm' a (by unfold n at hi; omega)
  have hvalid (i : ℕ) (hi : i < n) : StageRAM.FitsStrip W (layouts i) x.mem := by
    refine { h.fits i hi with data := ?_ }
    intro a ha hb
    have hlt : a < scratch := hb.trans_le (h.fits i hi).above
    rw [hm' a hlt]
    exact (h.fits i hi).data a ha hb
  have ho' : (x.comap bank).regs StageRAM.output = atOut := by
    simpa only [Data.comap_regs, bank, wire_dest] using hp
  obtain ⟨y, hy, ⟨hyDest, hyWords, hyMem⟩, hyReg⟩ := ExecWithin.rename_post (wire_inj hf _)
    (StageRAM.exec_moves p side hit (x.comap bank) hm hw hw' hb hplane h.headersBelow hbelow hheaders
      hvalid (hfit.of_le (Nat.add_le_add_left hroom _))
      ((regs_before _ _ (by decide) hx).trans h.start)
      ((regs_before _ _ (by decide) hx).trans h.finish)
      ((regs_before _ _ (by decide) hx).trans h.increment) ho')
  simp only [Data.comap_regs, wire_dest] at hyDest
  refine ⟨y, hy, regs_after _ hx hyReg, ?_, hyWords, ?_⟩
  · simpa only [List.length_map] using hyDest
  · intro a ha
    rcases ha with ha | ⟨ha, ha'⟩
    · exact hyMem a (.inl ha)
    · exact hyMem a (.inr ⟨hout.trans ha, ha'⟩)


theorem wide_pos {u : ℕ} (hu : 0 < u) : 0 < wide u := by unfold wide; omega
theorem dense_pos {u : ℕ} (hu : 0 < u) : 0 < dense u := by unfold dense; omega

noncomputable def moveWord {m u : ℕ} (q : Board (Fin m) (Fin m)) (hm : 0 < m) (hu : 0 < u) :
    List (Move (Fin m) (Fin m)) :=
  let pick := Deterministic.preparation q u
  let prep := Deterministic.prepared q u
  MovePlan.planMoves pick u MovePlan.preparation ++
    StageRAM.stageMoves hm (wide_pos hu) (Deterministic.first prep hu) false ++
    StageRAM.stageMoves hm (dense_pos hu) (binarySymbol (Deterministic.tail prep hu 0)) false ++
    MovePlan.planMoves pick u [.middle] ++
    StageRAM.stageMoves hm (dense_pos hu) (binarySymbol (Deterministic.tail prep hu 1)) true

theorem execute_moveWord {m u : ℕ} (q : Board (Fin m) (Fin m)) (hm : 0 < m) (hu : 0 < u)
    (hq : ∀ i j, valid (q i j) = true) : execute (moveWord q hm hu) q = fun _ _ => solved := by
  have hp : execute (Sparse.prepare (Deterministic.preparation q u)) q = Deterministic.prepared q u :=
    funext fun i => funext fun j => Sparse.execute_prepare _ _ i j
  simp only [moveWord, execute_append, MovePlan.execute_planMoves, MovePlan.canonical_preparation, hp,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, MovePlan.canonicalScan]
  rw [StageRAM.execute_stageMoves_binary, StageRAM.execute_stageMoves_binary, StageRAM.execute_stageMoves]
  simpa only [Deterministic.route, execute_append] using
    Deterministic.execute_route _ hu (Deterministic.prepared_valid q u hq)

theorem moveWord_length {m u : ℕ} (q : Board (Fin m) (Fin m)) (hm : 0 < m) (hu : 0 < u)
    (hu64 : 64 ≤ u) (hq : ∀ i j, valid (q i j) = true) :
    ((moveWord q hm hu).length : ℝ) ≤ budget m u := by
  let prep := Deterministic.prepared q u
  have h₀ := StageRAM.firstMoves_length q hm hu hu64 hq (wide_pos hu)
  have h₁ := StageRAM.binaryMoves_length hm (dense_pos hu) (Deterministic.tail prep hu 0) false
  have h₂ := StageRAM.binaryMoves_length hm (dense_pos hu) (Deterministic.tail prep hu 1) true
  have hp := MovePlan.planMoves_length (Deterministic.preparation q u) u MovePlan.preparation
  have hmid := MovePlan.planMoves_length (Deterministic.preparation q u) u [.middle]
  rw [MovePlan.preparation_length] at hp
  have hp' : ((MovePlan.planMoves (Deterministic.preparation q u) u MovePlan.preparation).length : ℝ) ≤
      108 * (m : ℝ) := by exact_mod_cast hp
  have hmid' : ((MovePlan.planMoves (Deterministic.preparation q u) u [.middle]).length : ℝ) ≤ m := by
    have hh : (MovePlan.planMoves (Deterministic.preparation q u) u [.middle]).length ≤ m := by simpa using hmid
    exact_mod_cast hh
  simp only [moveWord, List.length_append, Nat.cast_add, budget]
  change _ ≤ _
  unfold prep at h₁ h₂
  linarith only [h₀, h₁, h₂, hp', hmid', show 0 ≤ (m : ℝ) by positivity]

structure Layout where
  scans : MovePlan.Layout
  prepHeader : ℕ
  midHeader : ℕ
  wideHeader : ℕ
  lowHeader : ℕ
  highHeader : ℕ
  planes : ℕ
  scratch : ℕ
  output : ℕ

structure Input {m u : ℕ} (l : Layout) (W : ℕ) (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (x : Data 228) : Prop where
  prep : ScanInput W l.scratch l.prepHeader u l.scans MovePlan.preparation
    (Deterministic.preparation q u) (x.comap prepBank)
  first : StageInput W (wide u) l.planes l.scratch l.wideHeader 0
    (Deterministic.first (Deterministic.prepared q u) hu) (x.comap firstBank)
  low : StageInput W (dense u) l.planes l.scratch l.lowHeader 1
    (binarySymbol (Deterministic.tail (Deterministic.prepared q u) hu 0)) (x.comap lowBank)
  mid : ScanInput W l.scratch l.midHeader u l.scans [.middle]
    (Deterministic.preparation q u) (x.comap midBank)
  high : StageInput W (dense u) l.planes l.scratch l.highHeader 2
    (binarySymbol (Deterministic.tail (Deterministic.prepared q u) hu 1)) (x.comap highBank)
  space : Fits W (l.output + 217 * m ^ 2)
  disjoint : l.scratch + 2 * m ≤ l.output
  start : x.regs dest = l.output

theorem exec_from {m u W first : ℕ} (l : Layout) (q : Board (Fin m) (Fin m))
    (x : Data 228) (hu : 0 < u) (h : Input l W q hu x) (hm : 0 < m)
    (hw : wide u ≤ m) (hb : m.log2 + 1 ≤ 2 * dense u)
    (hfirst : l.scratch + 2 * m ≤ first) (hstart : first ≤ l.output) :
    let word := moveWord q hm hu
    ∃ y, ExecWithin W code x y (7151 * m ^ 2 + 10) ∧
      y.regs dest = l.output + word.length ∧
      Block.HoldsList l.output (word.map encodeMove) y.mem ∧
      ∀ a, MemoryFrame l.scratch first l.output a → y.mem a = x.mem a := by
  have hle : dense u ≤ wide u := by unfold dense wide; omega
  have hscan := emit_scan x (off := 0) (by decide) l.scans MovePlan.preparation _ h.prep
    (show l.scratch ≤ first by omega)
  have hwide := emit_stage x (off := 16) (by decide) 0 false _
    hm (wide_pos hu) hw (by omega) h.first hfirst
  have hlow := emit_stage x (off := 81) (by decide) 1 false _
    hm (dense_pos hu) (hle.trans hw) hb h.low hfirst
  have hmid := emit_scan x (off := 146) (by decide) l.scans [.middle] _ h.mid
    (show l.scratch ≤ first by omega)
  have hhigh := emit_stage x (off := 162) (by decide) 2 true _
    hm (dense_pos hu) (hle.trans hw) hb h.high hfirst
  have hwhole := hscan.seq (hwide.seq (hlow.seq (hmid.seq hhigh)))
  have hm' : m ≤ m ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hm
  have hfit := h.space.of_le (show l.output + (MovePlan.preparation.length * m +
      (36 * m ^ 2 + (36 * m ^ 2 + ([MovePlan.Scan.middle].length * m + 36 * m ^ 2)))) ≤
      l.output + 217 * m ^ 2 by
        rw [MovePlan.preparation_length]
        simp only [List.length_singleton, Nat.one_mul]
        omega)
  obtain ⟨y, hy, _, hyOut, hyWord, hyMem⟩ := hwhole.2 x l.output
    (fun _ _ _ => rfl) (fun _ _ => rfl) h.start hstart hfit
  have hWord : Block.HoldsList l.output ((moveWord q hm hu).map encodeMove) y.mem := by
    simpa only [moveWord, List.map_append, List.append_assoc] using hyWord
  have hOut : y.regs dest = l.output + (moveWord q hm hu).length := by
    simpa only [moveWord, List.length_append, List.length_map, Nat.add_assoc] using hyOut
  refine ⟨y, hy.mono ?_, hOut, hWord, hyMem⟩
  rw [MovePlan.preparation_length]
  simp only [List.length_singleton, Nat.mul_one]
  calc
    _ = 3663 * m ^ 2 + 1199 * m + 2289 + 10 := by ring
    _ ≤ _ := by
      have h₁ : 1 ≤ m ^ 2 := hm.trans_le hm'
      omega

theorem exec {m u W : ℕ} (l : Layout) (q : Board (Fin m) (Fin m))
    (x : Data 228) (hu : 0 < u) (h : Input l W q hu x) (hm : 0 < m)
    (hw : wide u ≤ m) (hb : m.log2 + 1 ≤ 2 * dense u) :
    let word := moveWord q hm hu
    ∃ y, ExecWithin W code x y (7151 * m ^ 2 + 10) ∧
      y.regs dest = l.output + word.length ∧
      Block.HoldsList l.output (word.map encodeMove) y.mem := by
  obtain ⟨y, hy, hd, hw, _⟩ := exec_from l q x hu h hm hw hb h.disjoint le_rfl
  exact ⟨y, hy, hd, hw⟩

end Rubik.Flat.FourChoice.EmitRAM
