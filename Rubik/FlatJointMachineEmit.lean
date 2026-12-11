module

public import Rubik.FlatJointRoutines
import all Rubik.FlatFourChoiceEmitRAM
import Mathlib.Tactic

/-! The grouped move emitter and the two inter-pass row scans append to a
common output stream. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM RAMGeometryExpr
open Rubik.Flat.FourChoice
open FourChoice.StageRAM
open Rubik.Flat.Ternary
open Rubik.Flat.Ternary.GroupedRAM (encodeMove rowTag)

abbrev wFor (t m : ℕ) := width t (unitFor t m)

def stripLayout (t m i : ℕ) : Rubik.Flat.Ternary.GroupedRAM.Layout :=
  StageRAM.layout m (wFor t m) i (planes t m) (scratch t m) 0

def stripCount (t m : ℕ) : ℕ := Sparse.oddStripCount m (wFor t m)

def stageArgs (i : Fin 65) : E :=
  if i = StageRAM.descriptor then exprBase 3
  else if i = StageRAM.descriptorEnd then exprBase 3 + exprStrips * 17
  else if i = StageRAM.one then 1 else 0

theorem stage_good (i : Fin 65) : Good (stageArgs i) := by fin_cases i <;> decide

def stageCode : Code .standard R :=
  call (by decide) (some StageRAM.output) stageArgs (Good.sized stage_good) (StageRAM.code false)

theorem plane_cells {t m : ℕ} {a : ℕ}
    (hm : 0 < m) (ha : planes t m ≤ a) (hb : a < planes t m + 2 * m * m) :
    ∃ (i j : Fin m) (s : Fin 2), a = Rubik.Flat.Ternary.PlanesRAM.slot (planes t m) (0, s) i j := by
  let n := a - planes t m
  have hn : n < 2 * m * m := by unfold n; omega
  have hr : n / m < 2 * m := (Nat.div_lt_iff_lt_mul hm).mpr hn
  let i : Fin m := ⟨n / m / 2, by omega⟩
  let j : Fin m := ⟨n % m, Nat.mod_lt _ hm⟩
  let s : Fin 2 := ⟨n / m % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨i, j, s, ?_⟩
  have he : 2 * i.val + s.val = n / m := by change 2 * (n / m / 2) + n / m % 2 = n / m; omega
  have hq : n = (n / m) * m + j.val := by
    have h := Nat.mod_add_div n m
    unfold j
    rwa [Nat.add_comm, Nat.mul_comm m, Eq.comm] at h
  have hslot : Rubik.Flat.Ternary.PlanesRAM.slot (planes t m) (0, s) i j = planes t m + (2 * i.val + s.val) * m + j.val := by
    simp [Rubik.Flat.Ternary.PlanesRAM.slot, Rubik.Flat.Ternary.PlanesRAM.planeBase, ]
  rw [hslot, he, Nat.add_assoc, ← hq]
  unfold n
  omega

theorem fits_strip {t m : ℕ} (i : ℕ) (hm : 0 < m) (hb : m.log2 + 1 ≤ 2 * wFor t m)
    (hit : Fin m → Fin m → Fin 4) (mem : ℕ → ℕ) (hp : PlaneExact (planes t m) 0 hit mem) :
    StageRAM.FitsStrip (wordWidth t m) (stripLayout t m i) mem := by
  let l := stripLayout t m i
  let w := wFor t m
  have hr := firstRow_height_le m w i
  have hrows : l.rows ≤ 2 * w := by
    change height m w i * 2 ≤ 2 * w
    have := height_le m w i
    omega
  have hspan : l.input + l.rows * m ≤ planes t m + 2 * m * m := by
    change Rubik.Flat.Ternary.PlanesRAM.planeBase m (planes t m) 0 + 2 * firstRow m w i * m +
      height m w i * 2 * m ≤ _
    simp only [Rubik.Flat.Ternary.PlanesRAM.planeBase, Fin.val_zero, Nat.zero_mul, Nat.add_zero]
    have h := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hr)
    rw [Nat.mul_add, Nat.add_mul] at h
    nlinarith
  have hroom : l.input + (l.rows + 1) * m ≤ flags t m := by
    have h := plane_end t m
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hbits : l.keyBits ≤ 16 * (m.log2 + 1) := by
    have h := width_le_log t m
    change height m w i * 2 + (m.log2 + 1) ≤ _
    change w ≤ _ at h
    change _ ≤ 2 * w at hb
    have hh := height_le m w i
    omega
  have hcap : 2 ^ l.rows * m ≤ 2 ^ l.keyBits := by
    change 2 ^ l.rows * m ≤ 2 ^ (l.rows + (m.log2 + 1))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ ((Nat.log2_lt hm.ne').mp (Nat.lt_succ_self _)).le
  have hpow := fits_pow (t := t) (m := m) hbits
  have hrpow : Fits (wordWidth t m) (2 ^ l.rows) := hpow.of_le
    (Nat.pow_le_pow_right (by decide) (by change l.rows ≤ l.rows + (m.log2 + 1); omega))
  refine ⟨hm, ?_, fits_addr (hroom.trans (base_mono t m (by decide))), hrpow,
    hpow.of_le hcap, hcap, hpow.of_le Nat.lt_two_pow_self.le,
    fits_addr ((by decide : 2 ≤ 1024).trans (limit_large t m)), ?_, ?_, ?_⟩
  · exact hspan.trans ((Nat.le_add_right _ m).trans ((plane_end t m).trans (base_mono t m (show 2 ≤ 8 by decide))))
  · apply fits_addr
    have h0 := limit_large t m
    have h1 : 1024 * (m + 1) ^ 2 ≤ limit t m := by unfold limit base pitch; omega
    change 18 * (2 * firstRow m w i + height m w i * 2 + 1) ≤ _
    nlinarith
  · apply fits_addr
    have h : 1024 * (m + 1) ^ 2 ≤ limit t m := by unfold limit base pitch; omega
    change 18 * (m + 1) ≤ _
    nlinarith
  · intro a ha hlt
    have hstart : planes t m ≤ l.input := by
      change planes t m ≤ Rubik.Flat.Ternary.PlanesRAM.planeBase m (planes t m) 0 + _
      simp [Rubik.Flat.Ternary.PlanesRAM.planeBase]
    obtain ⟨i', j', s, rfl⟩ := plane_cells hm (hstart.trans ha) (hlt.trans_le hspan)
    rw [hp i' j' s]
    exact fits_addr ((Bool.toNat_le _).trans ((by decide : 1 ≤ 1024).trans (limit_large t m)))


theorem stage_exec {t m : ℕ} (ht : 0 < t) (hm : 0 < m) (hw : 0 < wFor t m)
    (hwm : wFor t m ≤ m) (hb : m.log2 + 1 ≤ 2 * wFor t m)
    (x : Data R) (hr : Reads t m x) (p : ℕ) (hcur : x.regs dest = p) (hstart : out t m ≤ p)
    (hroom : p + 36 * m ^ 2 ≤ limit t m)
    (hit : Fin m → Fin m → Fin 4) (hP : PlaneExact (planes t m) 0 hit x.mem)
    (hH : Headers t m x.mem) :
    let moves := StageRAM.stageMoves hm hw hit false
    ∃ y, ExecWithin (wordWidth t m) stageCode x y (6000 * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = p + moves.length ∧ Block.HoldsList p (moves.map encodeMove) y.mem ∧
      ∀ a, a < scratch t m ∨ (out t m ≤ a ∧ a < p) → y.mem a = x.mem a := by
  let moves := StageRAM.stageMoves hm hw hit false
  let w := wFor t m
  have hbelow : scratch t m + 2 * m ≤ out t m := span_poly (by nlinarith)
  have hcap : roomPrefix (fun i => stripLayout t m i) (stripCount t m) ≤ 36 * m ^ 2 :=
    FourChoice.EmitRAM.stage_room (m := m) (w := w) (planes := planes t m) (scratch := scratch t m)
      0 hw hwm
  obtain ⟨y, hy, hread, ⟨hO, hWords, hFrame⟩, _⟩ := call_exec (n := 65) (time := 1221 * m ^ 2 + 2)
    (by decide) (some StageRAM.output) stageArgs (Good.sized stage_good) (StageRAM.code false) x hr
    (fun i => good_safe ht (stage_good i))
    (P := fun z => z.regs StageRAM.output = p + moves.length ∧
      Block.HoldsList p (moves.map encodeMove) z.mem ∧
      ∀ a, a < scratch t m ∨ (out t m ≤ a ∧ a < p) → z.mem a = x.mem a) (by
      intro a ham hargs hout
      have hs : a.regs StageRAM.descriptor = desc t m := by
        have hh := hargs StageRAM.descriptor (by decide)
        change a.regs StageRAM.descriptor = (exprBase 3).eval (params t m) at hh
        rwa [evalBase] at hh
      have he : a.regs StageRAM.descriptorEnd = desc t m + stripCount t m * 17 := by
        have hh := hargs StageRAM.descriptorEnd (by decide)
        change a.regs StageRAM.descriptorEnd = (exprBase 3).eval (params t m) +
          exprStrips.eval (params t m) * 17 at hh
        rwa [evalBase, evalStrips] at hh
      have h1 : a.regs StageRAM.one = 1 := hargs StageRAM.one (by decide)
      have ho : a.regs StageRAM.output = p := (hout StageRAM.output rfl).trans hcur
      have hdesc := (descriptor_end (t := t) (m := m) (w := w)).trans
        (base_mono t m (show 4 ≤ 8 by decide))
      have hP' : PlaneExact (planes t m) 0 hit a.mem := ham ▸ hP
      have hH' : Headers t m a.mem := ham ▸ hH
      obtain ⟨b, hbr, hO, hWords, hframe⟩ := StageRAM.exec_moves (base := desc t m)
        (scratch := scratch t m) (planes := planes t m) 0 false hit a hm hw hwm hb hP'
        hdesc (hbelow.trans hstart) hH' (fun i _ => fits_strip i hm hb hit a.mem hP')
        (fits_addr ((Nat.add_le_add_left hcap _).trans hroom)) hs he h1 ho
      exact ⟨b, hbr, hO, hWords, fun a ha =>
        (hframe a (ha.imp_right (fun hh => ⟨hbelow.trans hh.1, hh.2⟩))).trans (congrFun ham a)⟩)
  have hcost := setupTime_le (by decide) (some StageRAM.output) stageArgs (Good.sized stage_good)
  refine ⟨y, hy.mono (by nlinarith), hread, ?_, hWords, hFrame⟩
  simpa [bank] using hO

def flagArgs (i : Fin 37) : E :=
  ([0, dim, 1, exprWidth] : List E)[i.val]?.getD (if i = AfterRAM.dest then exprBase 2 else 0)

theorem flag_good (i : Fin 37) : Good (flagArgs i) := by fin_cases i <;> decide

def flagCode (k : JointCover.Pass) (b : Bool) : Code .standard R :=
  call (by decide) none flagArgs (Good.sized flag_good) (AfterRAM.code k.val b)

def scanArgs (b : Bool) (i : Fin 13) : E :=
  ([0, dim, exprBase 2, 1, 1, .constant (18 * (b.toNat + 1) + rowTag), 36, 0, 1] : List E)[i.val]?.getD 0

theorem scan_good (b : Bool) (i : Fin 13) : Good (scanArgs b i) := by cases b <;> fin_cases i <;> decide

def scanCode (b : Bool) : Code .standard R :=
  call (by decide) (some Rubik.Flat.Ternary.MoveScanRAM.output) (scanArgs b) (Good.sized (scan_good b))
    Rubik.Flat.Ternary.MoveScanRAM.code

def afterCode (k : JointCover.Pass) (b : Bool) : Code .standard R :=
  .seq (flagCode k b) (scanCode b)


theorem flags_end (t m : ℕ) : flags t m + m ≤ desc t m :=
  span_poly (t := t) (m := m) (s := 2) (by nlinarith)

theorem flag_exec {t m : ℕ} (k : JointCover.Pass) (b : Bool) (ht : 0 < t)
    (hwm : wFor t m ≤ m) (x : Data R) (hr : Reads t m x) :
    ∃ y, ExecWithin (wordWidth t m) (flagCode k b) x y
      (setupTime (by decide) none flagArgs + ((recordCost [AfterRAM.expr k.val b] + 3) * m + 2)) ∧
      Reads t m y ∧ y.regs dest = x.regs dest ∧
      (∀ i < m, y.mem (flags t m + i) = (Emit.afterFlag (wFor t m) k.val i b).toNat) ∧
      ∀ i, i < flags t m ∨ flags t m + m ≤ i → y.mem i = x.mem i := by
  let w := wFor t m
  have hm : m ≤ limit t m := params_bound ht 0
  have hlim := limit_large t m
  have hf : Fits (wordWidth t m) (flags t m + m) :=
    fits_addr ((flags_end t m).trans (base_mono t m (by decide)))
  obtain ⟨y, hy, hread, ⟨hyFlags, hyFrame⟩, hyDest⟩ := call_exec (n := 37)
    (time := (recordCost [AfterRAM.expr k.val b] + 3) * m + 2)
    (by decide) none flagArgs (Good.sized flag_good) (AfterRAM.code k.val b) x hr
    (fun i => good_safe ht (flag_good i))
    (P := fun a => (∀ i < m, a.mem (flags t m + i) = (Emit.afterFlag w k.val i b).toNat) ∧
      ∀ i, i < flags t m ∨ flags t m + m ≤ i → a.mem i = x.mem i) (by
      intro a ham hargs _
      have hvals (i : Fin 4) : a.regs (Fin.castLE (by decide) i) = AfterRAM.args m w i := by
        have hh := hargs (Fin.castLE (by decide) i) (Option.some_ne_none _)
        fin_cases i <;> exact hh
      have hh := hargs AfterRAM.dest (by decide)
      change a.regs AfterRAM.dest = (exprBase 2).eval (params t m) at hh
      rw [evalBase] at hh
      obtain ⟨c, hc, hbit, hframe⟩ := AfterRAM.exec k.val b a
        (fun i => by fin_cases i <;> simp [AfterRAM.args] <;> omega)
        ((by decide : 3 ≤ 1024).trans (limit_large t m))
        (fits_poly (Nat.pow_le_pow_right (by omega) (by decide))) hf
        (hvals AfterRAM.idx) (fun i _ => hvals i) hh
      exact ⟨c, hc, hbit, fun i hi => (hframe i hi).trans (congrFun ham i)⟩)
  exact ⟨y, hy, hread, hyDest rfl, hyFlags, hyFrame⟩

theorem after_exec {t m : ℕ} (k : JointCover.Pass) (b : Bool) (ht : 0 < t)
    (hwm : wFor t m ≤ m) (x : Data R) (hr : Reads t m x)
    (p : ℕ) (hcur : x.regs dest = p) (hstart : out t m ≤ p) (hroom : p + m ≤ limit t m) :
    let moves := Emit.afterWord m (wFor t m) k.val b
    ∃ y, ExecWithin (wordWidth t m) (afterCode k b) x y (4000 * (m + 1) ^ 2) ∧
      Reads t m y ∧ y.regs dest = p + moves.length ∧ Block.HoldsList p (moves.map encodeMove) y.mem ∧
      ∀ a, a < flags t m ∨ (flags t m + m ≤ a ∧ a < p) → y.mem a = x.mem a := by
  let w := wFor t m
  let moves := Emit.afterWord m w k.val b
  let l := AfterRAM.scan m (flags t m) b
  obtain ⟨y, hy, hread, hyDest, hyFlags, hyFrame⟩ := flag_exec k b ht hwm x hr
  obtain ⟨z, hz, hzRead, ⟨hzDest, hzWords, hzFrame⟩, _⟩ := call_exec (n := 13)
    (time := 11 * m + 2) (by decide) (some Ternary.MoveScanRAM.output)
    (scanArgs b) (Good.sized (scan_good b)) Ternary.MoveScanRAM.code y hread
    (fun i => good_safe ht (scan_good b i))
    (P := fun a => a.regs Ternary.MoveScanRAM.output = p + moves.length ∧
      Block.HoldsList p (moves.map encodeMove) a.mem ∧ (∀ i < p, a.mem i = y.mem i)) (by
      intro a ham hargs hout
      have hv : Ternary.MoveScanRAM.Registers l a := by
        constructor
        · exact hargs Ternary.MoveScanRAM.size (by decide)
        · have hh := hargs Ternary.MoveScanRAM.source (by decide)
          change a.regs Ternary.MoveScanRAM.source = (exprBase 2).eval (params t m) at hh
          rwa [evalBase] at hh
        · exact hargs Ternary.MoveScanRAM.stride (by decide)
        · exact hargs Ternary.MoveScanRAM.select (by decide)
        · exact hargs Ternary.MoveScanRAM.startWord (by decide)
        · exact hargs Ternary.MoveScanRAM.moveStride (by decide)
        · exact hargs Ternary.MoveScanRAM.one (by decide)
      have hn : flags t m + m ≤ p := (flags_end t m).trans
        ((base_mono t m (by decide : 3 ≤ 9)).trans hstart)
      have hmove : Fits (wordWidth t m) (Ternary.MoveScanRAM.moveAt l m) := by
        apply fits_addr
        change 18 * (b.toNat + 1) + rowTag + m * 36 ≤ _
        have h := Bool.toNat_le b
        have hlim : 1024 * (m + 1) ^ 2 ≤ limit t m := by unfold limit base pitch; omega
        have htag : rowTag ≤ 18 := by decide
        nlinarith
      obtain ⟨c, hc, hcur', hwords, hmem⟩ := Ternary.MoveScanRAM.exec l a hv
        (hargs Ternary.MoveScanRAM.index (by decide))
        ((hout Ternary.MoveScanRAM.output rfl).trans (hyDest.trans hcur))
        (fun i hi => by
          change i < m at hi
          change flags t m + i * 1 < p
          omega)
        hmove (fits_addr hroom)
      have he := AfterRAM.scan_words b a.mem (by rw [ham]; exact hyFlags)
      rw [he, List.length_map] at hcur'
      rw [he] at hwords
      exact ⟨c, hc, hcur', hwords, fun i hi => (hmem i (.inl hi)).trans (congrFun ham i)⟩)
  have hcost := setupTime_le (by decide) none flagArgs (Good.sized flag_good)
  have hcost' := setupTime_le (by decide) (some Ternary.MoveScanRAM.output)
    (scanArgs b) (Good.sized (scan_good b))
  have hrec : recordCost [AfterRAM.expr k.val b] + 3 ≤ 64 := by
    change 17 ≤ 64
    decide
  refine ⟨z, (hy.seq hz).mono (by nlinarith), hzRead, ?_, hzWords, ?_⟩
  · simpa [bank] using hzDest
  · intro i hi
    have hbefore : i < p := by
      rcases hi with h | h
      · exact h.trans_le ((base_mono t m (show 2 ≤ 9 by decide)).trans hstart)
      · exact h.2
    exact (hzFrame i hbefore).trans (hyFrame i (hi.imp_right And.left))

end Rubik.Flat.JointRouting.SolverRAM
