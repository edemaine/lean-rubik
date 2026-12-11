module

public import Rubik.FlatFourChoiceRAMMemory
import all Rubik.FlatFourChoiceRowChoiceRAM
import Mathlib.Tactic

/-! Check the dimensions, disjoint intervals, and score bounds for the
shared flat-solver memory layout. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM BlockTable

attribute [local irreducible] blockSize fixedEnd routeTable

theorem base_lt {m s t : ℕ} (h : s < t) : base m s < base m t := by
  have hf : 0 < pitch m := by unfold pitch; positivity
  unfold base
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hf) _

theorem within {m s len : ℕ} (hs : s < 40) (h : len ≤ pitch m) :
    base m s + len ≤ limit m := (span_le hs h).trans (Nat.le_add_right ..)

theorem poly_span (m a : ℕ) (h : a ≤ 1024 * (m + 1) ^ 2) : a ≤ pitch m :=
  h.trans (Nat.le_add_right ..)

theorem line_span (m a : ℕ) (h : a ≤ 1024) : a * m ≤ pitch m := by
  apply poly_span
  have hm : m ≤ (m + 1) ^ 2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  exact Nat.mul_le_mul h hm

theorem square_span (m a : ℕ) (h : a ≤ 1024) : a * m ^ 2 ≤ pitch m :=
  poly_span m _ (Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.le_succ _) _))

theorem dimensions_le_limit (m : ℕ) : m + 15984 ≤ limit m := by
  have h := within (m := m) (s := 0) (len := m) (by decide)
    (by simpa only [Nat.one_mul] using line_span m 1 (by decide))
  unfold limit at *
  have hb : m ≤ base m 40 := (Nat.le_add_left ..).trans
    (span_le (s := 0) (t := 40) (by decide) (by simpa only [Nat.one_mul] using line_span m 1 (by decide)))
  omega

theorem score_fits {m t : ℕ} (hm : 0 < m) (ht : t ≤ 2 * m.log2) :
    Fits (wordWidth m) (4 * (m * 12 ^ t)) := by
  have hl := (Nat.log2_lt hm.ne').mp (Nat.lt_succ_self m.log2)
  have h12 : 12 ^ t ≤ 2 ^ (4 * t) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide : 12 ≤ 2 ^ 4) _
  rw [fits_iff]
  calc
    _ ≤ 2 ^ 2 * (2 ^ (m.log2 + 1) * 2 ^ (4 * t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hl.le h12)
    _ = 2 ^ (2 + (m.log2 + 1 + 4 * t)) := by simp only [Nat.pow_add]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      unfold wordWidth logBound
      omega

private theorem table_end {m u : ℕ} (hw : wide u ≤ m) (k : Fin 3) (t : ℕ) (ht : t ≤ wide u) :
    TailTablesRAM.tableBase (base m 13) u k + t * (cap k u + 2) + (cap k u + 1) < base m 24 := by
  have hpos : t * (cap k u + 2) + (cap k u + 1) <
      Rubik.Flat.Ternary.TailTableRAM.length (cap k u) (wide u) := by
    have hh := Nat.mul_le_mul_right (cap k u + 2) (show t + 1 ≤ wide u + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    unfold Rubik.Flat.Ternary.TailTableRAM.length
    omega
  have hslot : Rubik.Flat.Ternary.TailTableRAM.length (cap k u) (wide u) ≤ TailTablesRAM.slotSize u :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (TailTablesRAM.cap_le _ _) _)
  have hlast := Nat.mul_le_mul_right (TailTablesRAM.slotSize u) (show k.val + 1 ≤ 3 from k.isLt)
  rw [Nat.add_mul, Nat.one_mul] at hlast
  have hcap : TailTablesRAM.slotSize u ≤ 2 * (m + 1) ^ 2 := by
    unfold TailTablesRAM.slotSize Rubik.Flat.Ternary.TailTableRAM.length
    calc
      _ ≤ (m + 1) * (2 * (m + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hf : 3 * TailTablesRAM.slotSize u ≤ pitch m := poly_span m _ (by omega)
  have hs := span_le (s := 13) (t := 24) (by decide) hf
  unfold TailTablesRAM.tableBase
  omega

private theorem flag_end {m : ℕ} (p r : Bool) :
    flagTable + 576 * (2 * p.toNat + r.toNat) + 576 ≤ base m 24 := by
  have hb : 2305 ≤ fixedEnd := by unfold fixedEnd; omega
  have ht : fixedEnd ≤ base m 24 := Nat.le_add_right ..
  unfold flagTable
  cases p <;> cases r <;> simp <;> omega

private theorem raw_end (m : ℕ) : base m 0 + m * m ≤ base m 24 :=
  span_le (by decide) (by simpa only [pow_two, Nat.one_mul] using square_span m 1 (by decide))

private theorem trial_end (m : ℕ) : base m 10 + m * 540 ≤ base m 24 :=
  span_le (by decide) (by simpa only [Nat.mul_comm] using line_span m 540 (by decide))

private theorem commit_end (m : ℕ) : base m 11 + m * 33 ≤ base m 24 :=
  span_le (by decide) (by simpa only [Nat.mul_comm] using line_span m 33 (by decide))


private theorem flag_eq {m u : ℕ} (i : Fin m) (a : Fin 12) (k : Fin 3) (v : ℕ) :
    (RowGeometryRAM.layout (rows m) m u i.val).row.flagTable a k + v =
      flagAddr (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u)) a k v := by
  simp only [RowGeometryRAM.layout, rows, RowGeometryRAM.flagOffset, flagAddr, RowGeometryRAM.parity_val]

private theorem row_field_addresses {m : ℕ} (i : Fin m) :
    base m 0 + i.val * m + m ≤ base m 24 ∧
    base m 10 + i.val * 540 + 540 ≤ base m 24 ∧
    base m 11 + i.val * 33 + 33 ≤ base m 24 := by
  have h (d : ℕ) : i.val * d + d ≤ m * d := by
    simpa only [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right d (show i.val + 1 ≤ m from i.isLt)
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (h m) _).trans (raw_end m)
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (h 540) _).trans (trial_end m)
  · rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (h 33) _).trans (commit_end m)

theorem row_ready {m u t bound : ℕ} (i : Fin m) (initial mem : ℕ → ℕ)
    (hw : wide u ≤ m) (hlog : wide u ≤ 2 * m.log2) (ht : t ≤ wide u)
    (hdiv : RowGeometryRAM.remaining m u i.val = t) (hbound : bound ≤ m)
    (q : Board (Fin m) (Fin m)) (hfixed : FixedTables initial) (hraw : EvenColors q initial)
    (hheaders : Headers m u initial) (htables : TailCells m u initial)
    (hframe : ∀ p < base m 24, mem p = initial p)
    (hc : ∀ j : Fin m, ∀ k, RowPassRAM.readCounts (base m 25) mem j k ≤ bound) :
    RowStepRAM.Valid (RowGeometryRAM.layout (rows m) m u i.val) (wordWidth m) bound u t mem := by
  let l := RowGeometryRAM.layout (rows m) m u i.val
  let flag := l.flagBase
  let scores := base m 26 + m
  let work := base m 26
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hb : base m 24 ≤ base m 25 := base_mono m (by decide)
  have hct : base m 25 + 3 * m ≤ work := span_le (by decide) (line_span m 3 (by decide))
  have h(static : ℕ) (hp : static < base m 24) : mem static = initial static := hframe static hp
  have hflags : flag + 576 ≤ base m 24 := by
    have he : flag + 576 = flagTable + 576 * (2 * (Conjugated.parity (i.val / wide u)).toNat +
        (Conjugated.parity (i.val / dense u)).toNat) + 576 := by
      simp only [flag, l, RowGeometryRAM.layout, RowGeometryRAM.flagOffset, rows, RowGeometryRAM.parity_val]
    rw [he]
    exact flag_end _ _
  obtain ⟨hsource, htr, hcom⟩ := row_field_addresses i
  have hwork : base m 24 ≤ work := hb.trans ((Nat.le_add_right ..).trans hct)
  have hws : work ≤ scores := Nat.le_add_right ..
  have hps : base m 24 ≤ scores := hwork.trans hws
  have hsh : Fits (wordWidth m) (scores + 12) := by
    apply addr_fits hm
    have hs : m + 12 ≤ pitch m := poly_span m _ (by nlinarith)
    exact (Nat.add_assoc .. ▸ within (m := m) (s := 26) (by decide) hs)
  have hvalue : Fits (wordWidth m) (bound + 1) := addr_fits hm (by have := dimensions_le_limit m; omega)
  have hfits : Fits (wordWidth m) (4 * (m * 12 ^ t)) := score_fits hm (ht.trans hlog)
  have ho : l.output < base m 25 := by
    have hs := span_le (m := m) (s := 24) (t := 25) (by decide)
      (by simpa only [Nat.one_mul] using line_span m 1 (by decide))
    exact (Nat.add_lt_add_left i.isLt _).trans_le hs
  have hread (a : ℕ) (ha : a < scores) : clear mem scores 12 a = mem a := by
    apply clear_of_not_owns
    change ¬(scores ≤ a ∧ _)
    omega
  refine ⟨ho, hsource.trans hb, hflags.trans hb, ?_, fun _ => rfl, hct, htr.trans hwork,
    hcom.trans hb, le_rfl, hsh, hfits, hvalue,
    addr_fits hm (by have := dimensions_le_limit m; omega), ?_, ?_, ?_⟩
  · intro a k
    simp [RowGeometryRAM.layout, RowStepRAM.commitLayout, Rubik.Flat.Ternary.CommitScanRAM.flagAddress]
  · rw [← hdiv]
    apply (hheaders.trials i).frame
    intro a _ ha
    have hlen : (RowChoiceRAM.trialWords l.row u (RowGeometryRAM.remaining m u i.val)).length = 540 := by
      rw [RowChoiceRAM.trialWords, RAMDescriptorWriter.records_length (s := 15) _ _ (fun _ => rfl)]
      simp
    rw [hlen] at ha
    exact h a (ha.trans_le htr)
  · intro k
    apply (hheaders.commits i k).frame
    intro a _ ha
    have hk := k.isLt
    change a < base m 11 + i.val * 33 + k.val * 11 + 11 at ha
    exact h a (by omega)
  · intro j
    obtain ⟨⟨a, k⟩, rfl⟩ := (finProdFinEquiv (m := 12) (n := 3)).surjective j
    let trial := RowChoiceRAM.trial l.row u t (finProdFinEquiv (a, k))
    change Rubik.Flat.Ternary.CandidateScanRAM.Valid trial (wordWidth m) bound (clear mem scores 12)
    have hbase : trial.flagTable = flag + 16 * k.val + 48 * a.val := by
      simp [trial, l, flag, RowChoiceRAM.trial, RowGeometryRAM.layout]
    have hf : trial.flagTable + 16 ≤ base m 24 := by
      have ha := a.isLt
      have hk := k.isLt
      rw [hbase]
      omega
    have htc : trial.layout.counters + m ≤ work := by
      have ht := Nat.mul_le_mul_right m (show k.val + 1 ≤ 3 from k.isLt)
      rw [Nat.add_mul, Nat.one_mul] at ht
      simp only [trial, RowChoiceRAM.trial, Equiv.symm_apply_apply, l, RowGeometryRAM.layout, rows, work] at *
      omega
    have hslot : trial.scoreSlot = scores + a.val := by simp [trial, l, RowChoiceRAM.trial, RowGeometryRAM.layout, rows, scores]
    have hta : trial.layout.tailRow =
        TailTablesRAM.tableBase (base m 13) u k + t * (cap k u + 2) := by
      simp [trial, l, RowChoiceRAM.trial, RowGeometryRAM.layout, rows, hdiv]
    have htel := table_end hw k t ht
    have htr' : trial.layout.columns = m := by simp [trial, RowChoiceRAM.trial, l, RowGeometryRAM.layout]
    have hspace : Fits (wordWidth m) (trial.layout.increments + trial.layout.columns) := by
      rw [htr']
      exact hsh.of_le (Nat.le_add_right ..)
    have hlen : trial.remaining = t := rfl
    have hyes : trial.yes = RowSelection.yes k := by simp [trial, RowChoiceRAM.trial]
    have hcap : trial.layout.cap = cap k u := by simp [trial, RowChoiceRAM.trial]
    have hy : trial.yes ≤ 12 := by rw [hyes]; unfold RowSelection.yes; have := k.isLt; omega
    refine ⟨hsource.trans hwork, hf.trans hwork, htc, ?_, ?_, hspace,
      ?_, hvalue, ?_, hy, ?_, ?_, ?_, ?_⟩
    · rw [hta, hcap]
      exact htel.trans_le hwork
    · right
      rw [hslot, htr']
      exact Nat.le_add_right ..
    · rw [htr', hlen]
      exact hfits.of_le (by omega)
    · have hv : clear mem scores 12 trial.scoreSlot = 0 := by
        rw [hslot]
        exact clear_of_owns ⟨Nat.le_add_right .., Nat.add_lt_add_left a.isLt _⟩
      rw [hv, Nat.zero_add]
      have htot := RowChoiceRAM.total_le trial (clear mem scores 12) hy
      exact hfits.of_le (htot.trans (by rw [htr', hlen]; omega))
    · intro j hj
      let c : Fin m := ⟨j, htr' ▸ hj⟩
      change clear mem scores 12 (base m 0 + i.val * m + c.val) < 16
      have ha : base m 0 + i.val * m + c.val < base m 24 :=
        (Nat.add_lt_add_left c.isLt _).trans_le hsource
      rw [hread _ (ha.trans_le hps), h _ ha, hraw i c]
      exact RowFlagsRAM.encodeOrbit_lt _
    · intro b hb
      have hf' : trial.flagTable + b < base m 24 := by omega
      rw [hread _ (hf'.trans_le hps), h _ hf']
      have he : trial.flagTable + b =
          flagAddr (Conjugated.parity (i.val / wide u)) (Conjugated.parity (i.val / dense u)) a k b := by
        simpa only [trial, RowChoiceRAM.trial, Equiv.symm_apply_apply, l] using flag_eq (u := u) i a k b
      rw [he, hfixed.flags _ _ _ _ _ hb]
      unfold RowFlagsRAM.flag
      cases decide ((allowed (Conjugated.parity (i.val / wide u))
        (Conjugated.parity (i.val / dense u)) (Sparse.sample a (RowFlagsRAM.decodeOrbit b))).card = sizeAt k) <;> decide
    · intro j hj
      let c : Fin m := ⟨j, htr' ▸ hj⟩
      have hlt : trial.layout.counters + j < work := by have : j < m := c.isLt; omega
      rw [hread _ (hlt.trans_le hws)]
      simpa only [trial, RowChoiceRAM.trial, Equiv.symm_apply_apply, l, RowGeometryRAM.layout, rows,
        RowPassRAM.readCounts, c] using hc c k
    · intro b hb
      rw [hcap] at hb
      rw [hta]
      have hh : TailTablesRAM.tableBase (base m 13) u k + t * (cap k u + 2) + b < base m 24 := by omega
      rw [hread _ (hh.trans_le hps), h _ hh, hyes, hcap, hlen]
      exact htables k t ht b hb


theorem prep_ready {m u : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 74)
    (hu : 0 < u) (hw : wide u ≤ m) (hlog : wide u ≤ 2 * m.log2)
    (hf : FixedTables x.mem) (hr : EvenColors q x.mem) (h : Headers m u x.mem)
    (ht : TailCells m u x.mem)
    (hstart : x.regs PrepRAM.cursor = base m 8)
    (hstop : x.regs PrepRAM.stop = base m 8 + Sparse.oddStripCount m (wide u) * 7)
    (hunit : x.regs PrepRAM.unit = 1) :
    PrepRAM.Input (prep m u) (wordWidth m) q x := by
  have hm : 0 < m := (EmitRAM.wide_pos hu).trans_le hw
  have h₁ := (Sparse.oddStripCount_bounds m (wide u)).2
  have h₂ := Nat.div_le_self m (wide u)
  have hdesc : Sparse.oddStripCount m (wide u) * 7 ≤ pitch m := poly_span m _ (by nlinarith)
  have hm1 : m ≤ pitch m := by simpa only [Nat.one_mul] using line_span m 1 (by decide)
  have hscratch : Fits (wordWidth m) (base m 26) := addr_fits hm
    ((base_mono m (show 26 ≤ 40 by decide)).trans (Nat.le_add_right ..))
  refine ⟨span_le (s := 8) (t := 24) (by decide) hdesc, span_le (s := 24) (t := 25) (by decide) hm1,
    span_le (s := 25) (t := 26) (by decide) (line_span m 3 (by decide)), hscratch,
    ?_, h.strips, ?_, hstart, hstop, hunit, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro t
    have hh := StageRAM.firstRow_height_le m (wide u) t.val
    have hspace : m * 14 ≤ pitch m := by simpa only [Nat.mul_comm] using line_span m 14 (by decide)
    have hpre := span_le (m := m) (s := 9) (t := 24) (by decide) hspace
    change base m 9 + StageRAM.firstRow m (wide u) t.val * 14 +
      (PrepRAM.StripRows m u t).length * 14 ≤ base m 24
    have hlen : (PrepRAM.StripRows m u t).length = StageRAM.height m (wide u) t.val := PrepRAM.rows_length ..
    omega
  · intro t i
    let k := (PrepRAM.StripRows m u t).get i
    have hk := PrepRAM.rowOf_get i
    have hh : base m 9 + StageRAM.firstRow m (wide u) t.val * 14 + i.val * 14 = base m 9 + k.val * 14 := by
      rw [show k.val = _ from hk, Nat.add_mul, Nat.add_assoc]
    change Block.HoldsList (base m 9 + StageRAM.firstRow m (wide u) t.val * 14 + i.val * 14)
      ((RowPassRAM.fields (RowGeometryRAM.layout (rows m) m u k.val)).map Prod.snd) x.mem
    rw [hh]
    exact h.rows k
  · intro t i j
    let k := (PrepRAM.StripRows m u t).get i
    exact ⟨(Nat.add_lt_add_left j.isLt _).trans_le (row_field_addresses k).1, hr k j⟩
  · intro t i a k b hb
    let j := (PrepRAM.StripRows m u t).get i
    let p := Conjugated.parity (j.val / wide u)
    let r := Conjugated.parity (j.val / dense u)
    let address := (RowGeometryRAM.layout (rows m) m u j.val).row.flagTable a k + b
    change address < base m 24 ∧ x.mem address = RowFlagsRAM.flag p r a k b
    unfold address
    rw [flag_eq (u := u)]
    have hf' := flag_end (m := m) p r
    have ha := a.isLt
    have hk := k.isLt
    exact ⟨by change flagAddr p r a k b < base m 24; unfold flagAddr; omega, hf.flags p r a k b hb⟩
  · intro t i mem hframe hc
    let k := (PrepRAM.StripRows m u t).get i
    have hlen : (PrepRAM.StripRows m u t).length = StageRAM.height m (wide u) t.val := PrepRAM.rows_length ..
    have hh := StageRAM.height_le m (wide u) t.val
    have hib := i.isLt
    exact row_ready k x.mem mem hw hlog (by omega) (RowGeometryRAM.remaining_eq hu t i)
      (by omega) q hf hr h ht hframe hc

end Rubik.Flat.FourChoice.RAMLayout
