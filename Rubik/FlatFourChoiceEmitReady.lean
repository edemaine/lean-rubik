module

public import Rubik.FlatFourChoiceCoreReady
import Mathlib.Tactic

/-! Verify the shared memory layout at the move emitter's entry point. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM

private theorem plane_slot_lt {m : ℕ} (p : Rubik.Flat.Ternary.PlanesRAM.Field) (i j : Fin m) :
    Rubik.Flat.Ternary.PlanesRAM.slot (base m 31) p i j < base m 32 := by
  have hstage := Nat.mul_le_mul_right (2 * m * m) (Nat.le_of_lt_succ p.1.isLt)
  have hside := Nat.mul_le_mul_right m (Nat.le_of_lt_succ p.2.isLt)
  have hrow := Nat.mul_le_mul_right (2 * m) (show i.val + 1 ≤ m from i.isLt)
  rw [Nat.add_mul, Nat.one_mul] at hrow
  have hj := j.isLt
  have hb := span_le (s := 31) (t := 32) (by decide) (quadratic_span m 6 (by decide))
  have he : (2 * i.val + p.2.val) * m = i.val * (2 * m) + p.2.val * m := by ring
  unfold Rubik.Flat.Ternary.PlanesRAM.slot Rubik.Flat.Ternary.PlanesRAM.planeBase
  rw [he]
  simp only [Nat.mul_assoc] at hstage ⊢
  have hrow' : m * (2 * m) = 2 * (m * m) := by ring
  rw [hrow'] at hrow
  omega

private theorem plane_address {m w t a : ℕ} (hm : 0 < m) (p : Fin 3)
    (ha : (StageRAM.layout m w t (base m 31) (base m 32) p).input ≤ a)
    (hb : a < (StageRAM.layout m w t (base m 31) (base m 32) p).input +
      (StageRAM.layout m w t (base m 31) (base m 32) p).rows * m) :
    ∃ (i j : Fin m) (side : Fin 2), a = Rubik.Flat.Ternary.PlanesRAM.slot (base m 31) (p, side) i j := by
  let l := StageRAM.layout m w t (base m 31) (base m 32) p
  let d := a - l.input
  have hd : d < (StageRAM.height m w t * 2) * m := by
    change a < l.input + (StageRAM.height m w t * 2) * m at hb
    unfold d
    change l.input ≤ a at ha
    omega
  let x : Fin (StageRAM.height m w t * 2) := ⟨d / m, (Nat.div_lt_iff_lt_mul hm).mpr hd⟩
  let j : Fin m := ⟨d % m, Nat.mod_lt _ hm⟩
  let p' := (finProdFinEquiv (m := StageRAM.height m w t) (n := 2)).symm x
  let row := StageRAM.rowOf p'.1
  have hpair : p'.2.val + 2 * p'.1.val = x.val :=
    congrArg Fin.val (finProdFinEquiv.apply_symm_apply x)
  have hpos : l.input + x.val * m + j.val = a := by
    have he := Nat.div_add_mod d m
    rw [Nat.mul_comm m (d / m)] at he
    change d / m * m + d % m = d at he
    change l.input + d / m * m + d % m = a
    rw [Nat.add_assoc, he]
    exact Nat.add_sub_of_le ha
  refine ⟨row, j, p'.2, ?_⟩
  rw [← hpos, ← hpair]
  unfold l Rubik.Flat.Ternary.PlanesRAM.slot StageRAM.layout
  change _ + 2 * StageRAM.firstRow m w t * m + (p'.2.val + 2 * p'.1.val) * m + j.val =
    _ + (2 * (StageRAM.firstRow m w t + p'.1.val) + p'.2.val) * m + j.val
  ring

private theorem log_power_fits {m u w : ℕ} (_hm : 0 < m) (hw : w ≤ wide u) (hlog : wide u ≤ 2 * m.log2)
    (h : m.log2 + 1 ≤ 2 * w) : Fits (wordWidth m) (2 ^ (4 * w)) := by
  rw [fits_iff]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  unfold wordWidth logBound
  omega

private theorem strip_above {m w t : ℕ} (p : Fin 3) :
    (StageRAM.layout m w t (base m 31) (base m 32) p).input +
        ((StageRAM.layout m w t (base m 31) (base m 32) p).rows + 1) * m ≤ base m 32 := by
  have hrow := Nat.mul_le_mul_right (2 * m) (StageRAM.firstRow_height_le m w t)
  have hstage := Nat.mul_le_mul_right (2 * m * m) (Nat.le_of_lt_succ p.isLt)
  have hb := span_le (m := m) (s := 31) (t := 32) (by decide)
    (poly_span m (6 * m * m + m) (by nlinarith))
  have he : (StageRAM.layout m w t (base m 31) (base m 32) p).input +
        ((StageRAM.layout m w t (base m 31) (base m 32) p).rows + 1) * m =
      base m 31 + p.val * (2 * m * m) +
        (StageRAM.firstRow m w t + StageRAM.height m w t) * (2 * m) + m := by
    unfold StageRAM.layout Rubik.Flat.Ternary.PlanesRAM.planeBase
    ring
  rw [he]
  have hm : m * (2 * m) = 2 * (m * m) := by ring
  rw [hm] at hrow
  simp only [Nat.mul_assoc] at hstage hb ⊢
  omega


private theorem scalar_fit {m a : ℕ} (hm : 0 < m) (ha : a ≤ 1024 * (m + 1) ^ 2) :
    Fits (wordWidth m) a :=
  addr_fits hm ((Nat.le_add_left a _).trans (within (s := 0) (by decide) (poly_span m a ha)))

private theorem fits_strip {m u w t : ℕ} (hm : 0 < m) (hw : w ≤ wide u) (_hwide : wide u ≤ m)
    (hlog : wide u ≤ 2 * m.log2) (hb : m.log2 + 1 ≤ 2 * w)
    (p : Fin 3) (hit : Fin m → Fin m → Fin 4) (mem : ℕ → ℕ)
    (h : StageRAM.PlaneExact (base m 31) p hit mem) :
    StageRAM.FitsStrip (wordWidth m) (StageRAM.layout m w t (base m 31) (base m 32) p) mem := by
  let l := StageRAM.layout m w t (base m 31) (base m 32) p
  have hinput : l.input + (l.rows + 1) * m ≤ base m 32 := strip_above p
  have huv : l.rows ≤ 2 * w := by
    have h := StageRAM.height_le m w t
    change StageRAM.height m w t * 2 ≤ 2 * w
    omega
  have hlen : l.rows + m.log2 + 1 = l.keyBits := Nat.add_assoc ..
  have hkey : l.keyBits ≤ 4 * w := by omega
  have hp := log_power_fits hm hw hlog hb
  have hx : Fits (wordWidth m) (2 ^ l.keyBits) :=
    hp.of_le (Nat.pow_le_pow_right (by decide) hkey)
  have hmul : 2 ^ l.rows * m ≤ 2 ^ l.keyBits := by
    rw [← hlen, Nat.add_assoc, Nat.pow_add]
    have hh := (Nat.log2_lt hm.ne').mp (Nat.lt_succ_self m.log2)
    exact Nat.mul_le_mul_left _ hh.le
  refine ⟨hm, ?_, (dimension_fit hm (s := 32) (by decide)).of_le hinput,
    hp.of_le (Nat.pow_le_pow_right (by decide) (show l.rows ≤ 4 * w by omega)), hx.of_le hmul, hmul,
    hx.of_le (Nat.lt_two_pow_self.le), scalar_fit hm (by nlinarith), ?_,
    scalar_fit hm (by change 18 * (m + 1) ≤ _; nlinarith), ?_⟩
  · have hh := Nat.mul_le_mul_right m (Nat.le_succ l.rows)
    exact (Nat.add_le_add_left hh _).trans hinput
  · apply scalar_fit hm
    have hr := StageRAM.firstRow_height_le m w t
    change 18 * (2 * StageRAM.firstRow m w t + StageRAM.height m w t * 2 + 1) ≤ _
    nlinarith
  · intro a ha hb'
    obtain ⟨i, j, b, he⟩ := plane_address hm p ha hb'
    rw [he, h i j b]
    exact (scalar_fit hm (a := 1) (by nlinarith)).of_le (by
      cases (hit i j).val.testBit b.val <;> decide)

def StageHeaders (m w pbase : ℕ) (p : Fin 3) (mem : ℕ → ℕ) : Prop :=
  ∀ t < Sparse.oddStripCount m w, Block.HoldsList (pbase + t * 17)
    ((StageRAM.fields (StageRAM.layout m w t (base m 31) (base m 32) p)).map Prod.snd) mem

private theorem stage_ready {m u w k : ℕ} (hm : 0 < m) (hw : w ≤ wide u) (_hwide : wide u ≤ m)
    (hlog : wide u ≤ 2 * m.log2) (hb : m.log2 + 1 ≤ 2 * w) (hk₀ : 7 ≤ k) (hk : k < 24)
    (p : Fin 3) (hit : Fin m → Fin m → Fin 4) (mem : ℕ → ℕ) (x : Data 65)
    (hplane : StageRAM.PlaneExact (base m 31) p hit x.mem) (h : StageHeaders m w (base m k) p mem)
    (hf : ∀ p, base m 7 ≤ p → p < base m 24 → x.mem p = mem p)
    (hc : x.regs StageRAM.descriptor = base m k)
    (hn : x.regs StageRAM.descriptorEnd = base m k + Sparse.oddStripCount m w * 17)
    (h1 : x.regs StageRAM.one = 1) :
    EmitRAM.StageInput (wordWidth m) w (base m 31) (base m 32) (base m k) p hit x := by
  have hcount : Sparse.oddStripCount m w * 17 ≤ pitch m := by
    have hn := (Sparse.oddStripCount_bounds m w).2
    have hd := Nat.div_le_self m w
    apply poly_span
    nlinarith
  have hdes := span_le (m := m) (t := 24) hk hcount
  refine ⟨hplane, fun t _ => fits_strip hm hw _hwide hlog hb p hit x.mem hplane,
    hdes.trans (base_mono m (by decide)), ?_, fun a b c => plane_slot_lt (p, c) a b, hc, hn, h1⟩
  intro i hi
  apply (h i hi).frame
  intro a hlo ha
  change a < base m k + i * 17 + 17 at ha
  exact hf a ((base_mono m hk₀).trans ((Nat.le_add_right ..).trans hlo)) (by omega)


def ScanHeaders (m hbase : ℕ) (plan : List MovePlan.Scan) (mem : ℕ → ℕ) : Prop :=
  ∀ t < plan.length, Block.HoldsList (hbase + t * 8)
    ((Rubik.Flat.Ternary.MoveScanPass.fields (MovePlan.layoutAt m (moves m 0).scans plan t)).map Prod.snd) mem

structure MoveHeaders (m u : ℕ) (mem : ℕ → ℕ) : Prop where
  prep : ScanHeaders m (base m 20) MovePlan.preparation mem
  mid : ScanHeaders m (base m 21) [.middle] mem
  first : StageHeaders m (wide u) (base m 17) 0 mem
  low : StageHeaders m (dense u) (base m 18) 1 mem
  high : StageHeaders m (dense u) (base m 19) 2 mem

structure MoveRegisters (m u : ℕ) (x : Data 228) : Prop where
  pc : (x.comap EmitRAM.prepBank).regs Rubik.Flat.Ternary.MoveScanPass.cursor = base m 20
  ps : (x.comap EmitRAM.prepBank).regs Rubik.Flat.Ternary.MoveScanPass.stop = base m 20 + MovePlan.preparation.length * 8
  p1 : (x.comap EmitRAM.prepBank).regs Rubik.Flat.Ternary.MoveScanPass.unit = 1
  fc : (x.comap EmitRAM.firstBank).regs StageRAM.descriptor = base m 17
  fs : (x.comap EmitRAM.firstBank).regs StageRAM.descriptorEnd = base m 17 + Sparse.oddStripCount m (wide u) * 17
  f1 : (x.comap EmitRAM.firstBank).regs StageRAM.one = 1
  lc : (x.comap EmitRAM.lowBank).regs StageRAM.descriptor = base m 18
  ls : (x.comap EmitRAM.lowBank).regs StageRAM.descriptorEnd = base m 18 + Sparse.oddStripCount m (dense u) * 17
  l1 : (x.comap EmitRAM.lowBank).regs StageRAM.one = 1
  mc : (x.comap EmitRAM.midBank).regs Rubik.Flat.Ternary.MoveScanPass.cursor = base m 21
  ms : (x.comap EmitRAM.midBank).regs Rubik.Flat.Ternary.MoveScanPass.stop = base m 21 + 8
  m1 : (x.comap EmitRAM.midBank).regs Rubik.Flat.Ternary.MoveScanPass.unit = 1
  hc : (x.comap EmitRAM.highBank).regs StageRAM.descriptor = base m 19
  hs : (x.comap EmitRAM.highBank).regs StageRAM.descriptorEnd = base m 19 + Sparse.oddStripCount m (dense u) * 17
  h1 : (x.comap EmitRAM.highBank).regs StageRAM.one = 1

private theorem scan_ready {m u k : ℕ} (hm : 0 < m) (hk₀ : 7 ≤ k) (hk : k < 24)
    (picks : Fin m → Fin 12) (plan : List MovePlan.Scan) (hn : plan.length ≤ 108)
    (mem : ℕ → ℕ) (x : Data 16)
    (h : ScanHeaders m (base m k) plan mem) (hs : ∀ p, base m 7 ≤ p → p < base m 24 → x.mem p = mem p)
    (hmem : MovePlan.Memory (moves m 0).scans u picks x.mem)
    (hc : x.regs Rubik.Flat.Ternary.MoveScanPass.cursor = base m k)
    (hstop : x.regs Rubik.Flat.Ternary.MoveScanPass.stop = base m k + plan.length * 8)
    (h1 : x.regs Rubik.Flat.Ternary.MoveScanPass.unit = 1) :
    EmitRAM.ScanInput (wordWidth m) (base m 32) (base m k) u (moves m 0).scans plan picks x := by
  have hspan : plan.length * 8 ≤ pitch m := poly_span m _ (by nlinarith)
  have hdesc := span_le (m := m) (t := 24) hk hspan
  have hm1 : m ≤ pitch m := by simpa using line_span m 1 (by decide)
  have hzero : 0 < base m 32 := base_lt (m := m) (s := 0) (by decide) |>.trans_le' (Nat.zero_le _)
  refine ⟨hmem, span_le (s := 24) (t := 32) (by decide) hm1,
    span_le (s := 7) (t := 32) (by decide) hm1, hzero, ?_,
    hdesc.trans (base_mono m (by decide)), ?_, hc, hstop, h1⟩
  · intro i hi
    unfold MovePlan.layoutAt
    have hr : GroupedRAM.rowTag < 18 := Cube.ColumnTurnsRAM.turnTag_lt ..
    have hc (b : Bool) : GroupedRAM.colTag b < 18 := Cube.ColumnTurnsRAM.turnTag_lt ..
    cases (plan[i]?.getD .middle)
    case rows a =>
      apply scalar_fit hm
      change 18 + GroupedRAM.rowTag + m * 36 ≤ _
      nlinarith
    case cols b =>
      apply scalar_fit hm
      change 18 + GroupedRAM.colTag b + m * 18 ≤ _
      have := hc b
      nlinarith
    case middle =>
      apply scalar_fit hm
      change 18 + GroupedRAM.rowTag + m * 36 ≤ _
      nlinarith
  · intro i hi
    apply (h i hi).frame
    intro a hlo ha
    change a < base m k + i * 8 + 8 at ha
    exact hs a ((base_mono m hk₀).trans ((Nat.le_add_right ..).trans hlo)) (by omega)

theorem emit_ready {m u out : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 228)
    (hu : 0 < u) (hw : wide u ≤ m) (hlog : wide u ≤ 2 * m.log2) (hb : m.log2 + 1 ≤ 2 * dense u)
    (mem : ℕ → ℕ) (hf : FixedTables mem) (hh : Headers m u mem) (h : MoveHeaders m u mem)
    (r : MoveRegisters m u x) (hframe : ∀ p, base m 7 ≤ p → p < base m 24 → x.mem p = mem p)
    (hzero : x.mem 0 = mem 0)
    (hp : CoreRAM.Picks (u := u) q (base m 24) x.mem)
    (hplanes : CoreRAM.ReadyPlanes q hu (base m 31) x.mem)
    (hstart : x.regs EmitRAM.dest = out) (hbase : base m 33 ≤ out) (hout : out ≤ base m 33 + 7 * m) :
    EmitRAM.Input (moves m out) (wordWidth m) q hu x := by
  have hm : 0 < m := (EmitRAM.wide_pos hu).trans_le hw
  have hsw : dense u ≤ wide u := by unfold dense wide; omega
  have hb' : m.log2 + 1 ≤ 2 * wide u := hb.trans (Nat.mul_le_mul_left _ hsw)
  have hc : base m 7 + m ≤ base m 24 := span_le (by decide)
    (by simpa using line_span m 1 (by decide))
  have hmem : MovePlan.Memory (moves m 0).scans u (Deterministic.preparation q u) x.mem :=
    ⟨hp, fun i => (hframe _ (Nat.le_add_right ..) ((Nat.add_lt_add_left i.isLt _).trans_le hc)).trans (hh.parity i),
      hzero.trans hf.zero⟩
  have hfit : Fits (wordWidth m) (out + 217 * m ^ 2) := by
    have hspan : 7 * m + 217 * m ^ 2 ≤ pitch m := poly_span m _ (by nlinarith)
    exact addr_fits hm ((Nat.add_le_add_right hout _).trans ((Nat.add_assoc ..).trans_le
      (within (m := m) (s := 33) (by decide) hspan)))
  have hpre : base m 32 + 2 * m ≤ out :=
    (span_le (s := 32) (t := 33) (by decide) (line_span m 2 (by decide))).trans hbase
  exact ⟨scan_ready hm (by decide) (by decide) _ _ (by rw [MovePlan.preparation_length]) mem _ h.prep hframe
      hmem r.pc r.ps r.p1,
    stage_ready (u := u) hm le_rfl hw hlog hb' (by decide) (by decide) _ _ mem _ (hplanes 0) h.first hframe r.fc r.fs r.f1,
    stage_ready (u := u) hm hsw hw hlog hb (by decide) (by decide) _ _ mem _ (hplanes 1) h.low hframe r.lc r.ls r.l1,
    scan_ready hm (by decide) (by decide) _ _ (by decide) mem _ h.mid hframe hmem r.mc r.ms r.m1,
    stage_ready (u := u) hm hsw hw hlog hb (by decide) (by decide) _ _ mem _ (hplanes 2) h.high hframe r.hc r.hs r.h1,
    hfit, hpre, hstart⟩

end Rubik.Flat.FourChoice.RAMLayout
