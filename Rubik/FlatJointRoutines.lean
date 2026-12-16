module

public import Rubik.FlatJointRAMCall
public import CslibFrontier.Computability.WordRAM.Allocation
import all Rubik.FlatFourChoiceEmitRAM
import Mathlib.Tactic

/-! Set up and call each routine in the fixed word-RAM solver. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM RAMGeometryExpr
open Rubik.Flat.FourChoice
open Rubik.Flat.FourChoice.StageRAM
open Rubik.Flat.Ternary.GroupedRAM (encodeMove rowTag)

def Good (e : E) : Prop := e.size ≤ 64 ∧ e.Arithmetic ∧ e.literalMax ≤ 1024

instance (e : E) : Decidable (Good e) := by unfold Good; infer_instance

theorem Good.sized {n : ℕ} {a : Fin n → E} (h : ∀ i, Good (a i)) : Sized a := fun i => (h i).1

theorem pitch_large (t m : ℕ) : 1024 ≤ pitch t m := by
  unfold pitch
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right ..)

theorem limit_large (t m : ℕ) : 1024 ≤ limit t m := by
  have h := pitch_large t m
  unfold limit base
  omega

theorem key_le_table {t : ℕ} (ht : 0 < t) : 16 ^ blockRows t ≤ Lookup.tableEnd t := by
  have hb : 0 < blockRows t := by unfold blockRows; positivity
  unfold Lookup.tableEnd
  calc
    _ ≤ 2 * 16 ^ blockRows t := by omega
    _ ≤ _ := (Nat.le_mul_of_pos_right _ hb).trans (Nat.le_mul_of_pos_right _ (by decide))

theorem params_bound {t m : ℕ} (ht : 0 < t) (i : Fin 6) : params t m i ≤ limit t m := by
  have hm : m + 1 ≤ limit t m := by unfold limit base pitch; nlinarith
  have hu : unitFor t m ≤ m := (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans (Nat.log2_le_self _))
  have ht' : blockRows t ≤ Lookup.tableEnd t := by
    unfold Lookup.tableEnd
    have he : 0 < 2 * 16 ^ blockRows t := by positivity
    calc
      _ ≤ (2 * 16 ^ blockRows t) * blockRows t := Nat.le_mul_of_pos_left _ he
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by decide)
  have hT : Lookup.tableEnd t ≤ limit t m := by unfold limit base; omega
  have hK := key_le_table ht
  have hlog := Nat.log2_le_self m
  fin_cases i <;> simp [params] <;> omega

theorem good_safe {t m : ℕ} (ht : 0 < t) {e : E} (h : Good e) :
    e.Safe (wordWidth t m) (params t m) := by
  apply Expr.safe_of_bound h.2.1 _ (limit t m) (params_bound ht)
    (h.2.2.trans (limit_large t m))
  exact fits_poly (Nat.pow_le_pow_right (by omega) h.1)

def paddingArgs : Fin 6 → E :=
  ![exprBase 0 + dim * dim, block * dim, 0, 1, 0, 0]

theorem padding_good (i : Fin 6) : Good (paddingArgs i) := by fin_cases i <;> decide

def paddingCode : Code .standard R :=
  call (by decide) none paddingArgs (Good.sized padding_good) (fillConst 0 1 2 3 4 5)

def Colors {m : ℕ} (t : ℕ) (q : Input m) (mem : ℕ → ℕ) : Prop :=
  ∀ i j : Fin m, mem (raw t m + i.val * m + j.val) =
    Ternary.RowFlagsRAM.encodeOrbit (q i j).val

theorem padding_exec {t m : ℕ} (ht : 0 < t) (q : Input m) (x : Data R)
    (hr : Reads t m x) (hc : Colors t q x.mem) :
    ∃ y, ExecWithin (wordWidth t m) paddingCode x y ((5 * blockRows t + 400) * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = x.regs dest ∧ Lookup.Padded t (raw t m) q y.mem ∧
      ∀ a, a < raw t m + m * m ∨ planes t m ≤ a → y.mem a = x.mem a := by
  let s := raw t m + m * m
  let length := blockRows t * m
  have hp : s + length ≤ planes t m := by
    have h := padded_below t m
    unfold s length
    rw [Nat.add_mul] at h
    omega
  have hf : Fits (wordWidth t m) (s + length) :=
    fits_addr (hp.trans (base_mono t m (by decide)))
  obtain ⟨y, hy, hread, hyMem, hdest⟩ := call_exec (n := 6) (time := 5 * length + 3)
    (by decide) none paddingArgs (Good.sized padding_good)
    (fillConst 0 1 2 3 4 5) x hr (fun i => good_safe ht (padding_good i))
    (P := fun v => v.mem = fill x.mem s length 0) (by
      intro a hm hargs _
      have h0 : a.regs 0 = s := by
        have ha := hargs 0 (by decide)
        change a.regs 0 = (exprBase 0).eval (params t m) + m * m at ha
        simpa only [s, evalBase] using ha
      have h1 : a.regs 1 = length := hargs 1 (by decide)
      have h2 : a.regs 2 = 0 := hargs 2 (by decide)
      have h3 : a.regs 3 = 1 := hargs 3 (by decide)
      obtain ⟨b, hb, _, _, hbm⟩ := fillConst_exec (x := a) (base := 0) (len := 1) (val := 2)
        (one := 3) (idx := 4) (addr := 5) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3
        (by rwa [h0, h1]) (by rw [h1]; exact hf.of_le (Nat.le_add_left ..))
      refine ⟨b, ?_, ?_⟩
      · rw [h1] at hb
        exact hb.within
      · simpa [hm, h0, h1, h2] using hbm)
  have hcost := setupTime_le (by decide) none paddingArgs (Good.sized padding_good)
  refine ⟨y, hy.mono (by
    have ha : m ≤ (m + 1) ^ 2 := by nlinarith
    have hb := Nat.mul_le_mul_left (blockRows t) ha
    have hc : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    unfold length
    nlinarith only [hcost, hb, hc]), hread, hdest rfl, ?_, ?_⟩
  · intro i hi j
    change y.mem = fill x.mem s length 0 at hyMem
    rw [hyMem]
    by_cases him : i < m
    · have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt him)
      rw [Nat.succ_mul] at hrow
      have hj := j.isLt
      rw [fill_of_not_owns (by change ¬(s ≤ raw t m + i * m + j.val ∧ _); unfold s; omega)]
      exact dite_eq_left him ▸ hc ⟨i, him⟩ j
    · have hrow := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul, Nat.add_mul] at hrow
      have hb := Nat.mul_le_mul_right m (le_of_not_gt him)
      have hj := j.isLt
      rw [fill_of_owns (by
          change s ≤ raw t m + i * m + j.val ∧ raw t m + i * m + j.val < s + length
          unfold s length
          omega),
        dite_eq_right him]
  · intro a ha
    change y.mem = fill x.mem s length 0 at hyMem
    rw [hyMem, fill_of_not_owns (by change ¬(s ≤ a ∧ a < s + length); unfold s at *; omega)]

def geometryArgs (i : Fin 74) : E :=
  ([0, exprStrips, 1, dim, exprWidth, exprBase 1, exprBase 8, 0, log] : List E)[i.val]?.getD
    (if i = StageGeometryRAM.dest then exprBase 3 else 0)

theorem geometry_good (i : Fin 74) : Good (geometryArgs i) := by fin_cases i <;> decide

def geometryCode : Code .standard R :=
  call (by decide) none geometryArgs (Good.sized geometry_good) StageGeometryRAM.code

def Headers (t m : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < Sparse.oddStripCount m (width t (unitFor t m)),
    Block.HoldsList (desc t m + i * 17)
      ((fields (layout m (width t (unitFor t m)) i (planes t m) (scratch t m) 0)).map Prod.snd) mem

theorem descriptor_end {t m w : ℕ} :
    desc t m + Sparse.oddStripCount m w * 17 ≤ base t m 4 := by
  apply span_poly
  have hh : Sparse.oddStripCount m w ≤ m + 2 :=
    (Sparse.oddStripCount_bounds m w).2.trans (Nat.add_le_add_right (Nat.div_le_self ..) _)
  nlinarith

theorem geometry_exec {t m : ℕ} (ht : 0 < t) (hw : 0 < width t (unitFor t m))
    (hwm : width t (unitFor t m) ≤ m) (x : Data R) (hr : Reads t m x) :
    ∃ y, ExecWithin (wordWidth t m) geometryCode x y
      ((RAMRegisterInit.cost (setupTasks (by decide : 74 ≤ 127) none geometryArgs)) +
        (RAMGeometryExpr.recordCost StageGeometryRAM.expressions + 3) * (m + 2) + 2) ∧
      Reads t m y ∧ y.regs dest = x.regs dest ∧ Headers t m y.mem ∧
      ∀ a, a < desc t m ∨ base t m 4 ≤ a → y.mem a = x.mem a := by
  let w := width t (unitFor t m)
  have hl : m + 2 ≤ limit t m := by unfold limit base pitch; nlinarith
  have hg (i : Fin 9) : StageGeometryRAM.args m w (planes t m) (scratch t m) 0 i ≤ limit t m := by
    have hh : Sparse.oddStripCount m w ≤ m + 2 :=
      (Sparse.oddStripCount_bounds m w).2.trans (Nat.add_le_add_right (Nat.div_le_self ..) _)
    have hlog := Nat.log2_le_self m
    have hP : planes t m ≤ limit t m := base_mono t m (by decide)
    have hS : scratch t m ≤ limit t m := base_mono t m (by decide)
    fin_cases i <;> simp [StageGeometryRAM.args] <;> omega
  have hf : Fits (wordWidth t m) (2 ^ (2 * w)) :=
    fits_pow (by have hh := width_le_log t m; unfold w at *; omega)
  obtain ⟨y, hy, hread, ⟨hh, hframe⟩, hd⟩ := call_exec (n := 74)
    (time := (recordCost StageGeometryRAM.expressions + 3) * (m + 2) + 2)
    (by decide) none geometryArgs (Good.sized geometry_good) StageGeometryRAM.code x hr
    (fun i => good_safe ht (geometry_good i))
    (P := fun z => Headers t m z.mem ∧
      ∀ a, a < desc t m ∨ base t m 4 ≤ a → z.mem a = x.mem a) (by
      intro a hmem hargs _
      have hvals (i : Fin 9) : a.regs (Fin.castLE (by decide) i) =
          StageGeometryRAM.args m w (planes t m) (scratch t m) 0 i := by
        have hh := hargs (Fin.castLE (by decide) i) (Option.some_ne_none _)
        fin_cases i <;> try exact hh
        · change _ = (exprBase 1).eval (params t m) at hh
          rwa [evalBase] at hh
        · change _ = (exprBase 8).eval (params t m) at hh
          rwa [evalBase] at hh
      obtain ⟨b, hb, hhead, hmem'⟩ := StageGeometryRAM.exec (0 : Fin 3) a hw hg (by omega)
        (fits_poly le_rfl) hf (fits_addr (descriptor_end.trans (base_mono t m (by decide))))
        (hvals StageGeometryRAM.idx) (fun i _ => hvals i)
        (by
          have hh := hargs StageGeometryRAM.dest (by decide)
          change a.regs StageGeometryRAM.dest = (exprBase 3).eval (params t m) at hh
          rwa [evalBase] at hh)
      exact ⟨b, hb, hhead, fun a ha =>
        (hmem' a (ha.imp_right (descriptor_end.trans ·))).trans (congrFun hmem a)⟩)
  exact ⟨y, by simpa only [geometryCode, setupTime, Nat.add_assoc] using hy, hread, hd rfl, hh, hframe⟩


def lookupLayout (t m : ℕ) (k : JointCover.Pass) : LookupRAM.Layout :=
  ⟨m, width t (unitFor t m), t, raw t m, planes t m, 0, k⟩

def lookupArgs (k : JointCover.Pass) (i : Fin 33) : E :=
  ([0, 2 * dim * dim, dim, exprWidth, block, radix, exprBase 0, exprBase 1, 0,
    .constant k.val, 1, 2, 42] : List E)[i.val]?.getD 0

set_option maxHeartbeats 3500000 in
theorem lookup_good (k : JointCover.Pass) (i : Fin 33) : Good (lookupArgs k i) := by
  fin_cases k <;> fin_cases i <;> decide

def lookupCode (k : JointCover.Pass) : Code .standard R :=
  call (by decide) none (lookupArgs k) (Good.sized (lookup_good k)) LookupRAM.code

def hit {m t : ℕ} (p : Portfolio t) (ht : 0 < t) (q : Input m) (k : JointCover.Pass) :
    Fin m → Fin m → Fin 4 :=
  symbols (width t (unitFor t m)) k.val (codes p ht (unitFor t m) q)

theorem plane_end (t m : ℕ) : planes t m + 2 * m * m + m ≤ flags t m := by
  rw [Nat.add_assoc]
  exact span_poly (t := t) (m := m) (s := 1) (by nlinarith)

theorem lookup_exec {t m : ℕ} (k : JointCover.Pass) (p : Portfolio t) (ht : 0 < t)
    (q : Input m) (x : Data R) (hr : Reads t m x)
    (hp : Lookup.Padded t (raw t m) q x.mem) (hT : LookupRAM.Table t 0 p x.mem) :
    ∃ y, ExecWithin (wordWidth t m) (lookupCode k) x y
      ((18 * blockRows t + 2400) * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = x.regs dest ∧ PlaneExact (planes t m) 0 (hit p ht q k) y.mem ∧
      ∀ a, a < planes t m ∨ flags t m ≤ a → y.mem a = x.mem a := by
  let l := lookupLayout t m k
  have hb : blockRows t ≤ limit t m := params_bound ht 4
  have hkey : 16 ^ blockRows t ≤ limit t m := params_bound ht 5
  have htab : Lookup.tableEnd t ≤ limit t m := params_bound ht 3
  have hf : LookupRAM.Bounds (wordWidth t m) l :=
    ⟨fits_addr ((padded_below t m).trans (base_mono t m (by decide))),
      fits_addr ((Nat.le_add_right (planes t m + 2 * m * m) m).trans
        ((plane_end t m).trans (base_mono t m (by decide)))),
      fits_addr (by simpa [l, lookupLayout] using htab),
      fits_addr hb, fits_addr hkey, fits_addr ((by decide : 42 ≤ 1024).trans (limit_large t m))⟩
  obtain ⟨y, hy, hyRead, ⟨hyPlane, hyMem⟩, hyDest⟩ := call_exec
    (n := 33) (time := (9 * blockRows t + 37) * (2 * m * m) + 2)
    (by decide) none (lookupArgs k) (Good.sized (lookup_good k)) LookupRAM.code x hr
    (fun i => good_safe ht (lookup_good k i))
    (P := fun v => PlaneExact (planes t m) 0 (hit p ht q k) v.mem ∧
      ∀ a, a < planes t m ∨ flags t m ≤ a → v.mem a = x.mem a) (by
      intro a ham ha _
      have hh : LookupRAM.Registers l a := by
        constructor
        · exact ha LookupRAM.stop (by decide)
        · exact ha LookupRAM.dim (by decide)
        · exact ha LookupRAM.stripWidth (by decide)
        · exact ha LookupRAM.blockSize (by decide)
        · exact ha LookupRAM.keyRange (by decide)
        · have hv := ha LookupRAM.input (by decide)
          change a.regs LookupRAM.input = (exprBase 0).eval (params t m) at hv
          rwa [evalBase] at hv
        · have hv := ha LookupRAM.output (by decide)
          change a.regs LookupRAM.output = (exprBase 1).eval (params t m) at hv
          rwa [evalBase] at hv
        · exact ha LookupRAM.table (by decide)
        · exact ha LookupRAM.stage (by decide)
        · exact ha LookupRAM.one (by decide)
        · exact ha LookupRAM.two (by decide)
        · exact ha LookupRAM.fields (by decide)
      obtain ⟨b, hbr, hbp, hbm⟩ := LookupRAM.exec l p ht _ rfl q a hh hf
        (ha LookupRAM.cursor (by decide)) (padded_below t m)
        (by simpa [l, lookupLayout] using table_below t m)
        (by change Lookup.Padded t (raw t m) q a.mem; rwa [ham])
        (by change LookupRAM.Table t 0 p a.mem; rwa [ham])
      refine ⟨b, hbr, ?_, ?_⟩
      · intro i j s
        have hh := hbp i j s
        simp only [Rubik.Flat.Ternary.PlanesRAM.slot,
          Rubik.Flat.Ternary.PlanesRAM.planeBase, hit, l, lookupLayout] at hh ⊢
        simpa [Nat.add_assoc, Nat.mul_comm i.val 2] using hh
      · intro a ha
        have h := plane_end t m
        have hm := hbm a (show a < planes t m ∨ planes t m + 2 * m * m ≤ a from
          ha.imp_right (by omega))
        exact hm.trans (congrFun ham a))
  have hcost := setupTime_le (by decide) none (lookupArgs k) (Good.sized (lookup_good k))
  exact ⟨y, hy.mono (by nlinarith), hyRead, hyDest rfl, hyPlane, hyMem⟩

end Rubik.Flat.JointRouting.SolverRAM
