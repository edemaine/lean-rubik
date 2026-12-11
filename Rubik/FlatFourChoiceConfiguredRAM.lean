module

public import Rubik.FlatFourChoiceEmitReady
import all Rubik.FlatFourChoiceOddInput
import all Rubik.FlatFourChoiceCoreReady
import all Rubik.FlatFourChoiceEmitReady
import Mathlib.Tactic

/-! The fixed solver programs on the shared, fully specified memory
layout, with geometry records installed. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM
attribute [local irreducible] fixedEnd routeTable BlockTable.blockSize

theorem MoveRegisters.congr {m u : ℕ} {x y : Data 228}
    (r : MoveRegisters m u x) (h : ∀ i, i ≠ EmitRAM.dest → y.regs i = x.regs i) :
    MoveRegisters m u y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := r
  constructor <;> simp only [Data.comap_regs] at * <;> rw [h _ (by decide)] <;> assumption


theorem even_ready {m u : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 387)
    (hu : 0 < u) (hu64 : 64 ≤ u) (hw : wide u ≤ m) (hlog : wide u ≤ 2 * m.log2)
    (hb : m.log2 + 1 ≤ 2 * dense u)
    (r : CoreRegisters m u (x.comap EvenRAM.coreBank)) (e : MoveRegisters m u (x.comap EvenRAM.emitBank))
    (hd : (x.comap EvenRAM.emitBank).regs EmitRAM.dest = base m 33)
    (hf : FixedTables x.mem) (hraw : EvenColors q x.mem) (hh : Headers m u x.mem) (ht : TailCells m u x.mem)
    (hmove : MoveHeaders m u x.mem) :
    EvenRAM.Input (even m u) (wordWidth m) q hu x := by
  refine ⟨core_ready q _ r hu hu64 hw hlog hf hraw hh ht, ?_⟩
  intro y hreg hm hp hplane
  exact emit_ready q y hu hw hlog hb x.mem hf hh hmove
    (e.congr (fun i _ => congrFun hreg i)) (fun p _ => hm p)
    (hm 0 ((Nat.zero_le (base m 0)).trans_lt (base_lt (by decide)))) hp hplane
    ((congrFun hreg _).trans hd) le_rfl (Nat.le_add_right ..)


theorem CoreRegisters.congr {m u : ℕ} {x y : Data 159}
    (r : CoreRegisters m u x) (h : y.regs = x.regs) : CoreRegisters m u y := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := r
  constructor <;> simp only [Data.comap_regs, h] at * <;> assumption

theorem Headers.frame {m u : ℕ} {src dest : ℕ → ℕ} (h : Headers m u src)
    (hf : ∀ p ≥ base m 7, dest p = src p) : Headers m u dest := by
  have hb (s : ℕ) (hs : 7 ≤ s) := base_mono m hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; apply (h.strips t).frame; exact fun a ha _ => hf a ((hb 8 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i; apply (h.rows i).frame; exact fun a ha _ => hf a ((hb 9 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i; apply (h.trials i).frame; exact fun a ha _ => hf a ((hb 10 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i k
    apply (h.commits i k).frame
    exact fun a ha _ => hf a (le_trans (hb 11 (by decide))
      (le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) ha)))
  · intro k; apply (h.tails k).frame; exact fun a ha _ => hf a ((hb 12 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i; apply (h.tags i).frame; exact fun a ha _ => hf a ((hb 14 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i; apply (h.routes i).frame; exact fun a ha _ => hf a ((hb 15 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i; apply (h.planes i).frame; exact fun a ha _ => hf a ((hb 16 (by decide)).trans (le_trans (Nat.le_add_right ..) ha))
  · intro i; exact (hf _ (Nat.le_add_right ..)).trans (h.parity i)

theorem FixedTables.frame {src dest : ℕ → ℕ} (h : FixedTables src)
    (hf : ∀ p < fixedEnd, dest p = src p) : FixedTables dest := by
  have he : fixedEnd = routeTable + 4096 := by unfold fixedEnd; rfl
  have hc : 4096 ≤ routeTable := by unfold routeTable maskTable; exact Nat.le_add_right ..
  refine ⟨(hf 0 (by omega)).trans h.zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p r a k v hv
    have ha := a.isLt
    have hk := k.isLt
    have hp : flagAddr p r a k v < fixedEnd := by
      unfold flagAddr flagTable
      cases p <;> cases r <;> simp <;> omega
    exact (hf _ hp).trans (h.flags p r a k v hv)
  · intro p r a v hv
    have ha := a.isLt
    have hp : tagAddr p r a v < fixedEnd := by
      unfold tagAddr tagTable
      cases p <;> cases r <;> simp <;> omega
    exact (hf _ hp).trans (h.tag p r a v hv)
  · intro i hi
    exact (hf (allowedTable + i) (by unfold allowedTable; omega)).trans (h.allowed i hi)
  · intro i hi
    exact (hf (identityTable + i) (by unfold identityTable; omega)).trans (h.identity i hi)
  · intro p i hi
    have hp := (Rubik.Flat.Ternary.PlanesRAM.fieldID p).isLt
    exact (hf (planeTable + (Rubik.Flat.Ternary.PlanesRAM.fieldID p).val * 16 + i) (by unfold planeTable; omega)).trans
      (h.plane p i hi)
  · intro i hi
    have hb : maskTable + 65536 ^ BlockTable.blockSize = routeTable := by unfold routeTable; rfl
    exact (hf (maskTable + i) (by omega)).trans (h.mask i hi)
  · intro i hi
    exact (hf (routeTable + i) (by omega)).trans (h.route i hi)
  · intro i hi
    exact (hf (oddTable + i) (by unfold oddTable; omega)).trans (h.odd i hi)

structure OddHeaders (m : ℕ) (mem : ℕ → ℕ) : Prop where
  cross : ∀ b : Bool, ∀ i < 7, Block.HoldsList (base m (22 + b.toNat) + i * 8)
    ((Rubik.Flat.Ternary.MoveScanPass.fields (Odd.FourChoiceRAM.PrefixRAM.layoutAt (odd m 0).cross m b i)).map Prod.snd) mem

structure OddRegisters {m : ℕ} (q : Odd.State m) (x : Data 431) : Prop where
  adjust : Odd.FourChoiceRAM.AdjustRAM.Registers (odd m 0).adjust m (q none none).toNat
    (x.comap Odd.FourChoiceRAM.SolverRAM.adjustBank)
  az : (x.comap Odd.FourChoiceRAM.SolverRAM.adjustBank).regs Odd.FourChoiceRAM.AdjustRAM.index = 0
  pflag : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.flag = (q none none).toNat
  pzero : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.zero = 0
  pone : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.one = 1
  pout : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.outRegister = base m 33
  pbase0 : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.base0 = base m 22
  plim0 : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.limit0 = base m 22 + 56
  pbase1 : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.base1 = base m 23
  plim1 : (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs Odd.FourChoiceRAM.PrefixRAM.limit1 = base m 23 + 56


private theorem prefix_move_fit {m : ℕ} (hm : 0 < m) (cen : Bool) (i : ℕ) :
    Fits (wordWidth m) (Rubik.Flat.Ternary.MoveScanRAM.moveAt (Odd.FourChoiceRAM.PrefixRAM.layoutAt (odd m 0).cross m cen i)
      (Odd.FourChoiceRAM.PrefixRAM.layoutAt (odd m 0).cross m cen i).length) := by
  apply scalar_fit hm
  have hr : GroupedRAM.rowTag < 18 := Cube.ColumnTurnsRAM.turnTag_lt ..
  have hc (b : Bool) : GroupedRAM.colTag b < 18 := Cube.ColumnTurnsRAM.turnTag_lt ..
  unfold Odd.FourChoiceRAM.PrefixRAM.layoutAt
  cases (Odd.FourChoiceRAM.PrefixRAM.scans[i]?.getD .pivot) with
  | pivot =>
    change GroupedRAM.rowTag + 1 * 0 ≤ _
    nlinarith
  | rows b =>
    cases b <;> simp only [Odd.FourChoiceRAM.PrefixRAM.scanLayout, Rubik.Flat.Ternary.MoveScanRAM.moveAt, Bool.toNat_false,
      Bool.toNat_true] <;> nlinarith
  | cols b =>
    change 18 + GroupedRAM.colTag b + m * 18 ≤ _
    nlinarith [hc b]
  | shiftRows =>
    change 18 + GroupedRAM.rowTag + m * 36 ≤ _
    nlinarith
  | shiftCols =>
    change 18 + GroupedRAM.colTag true + m * 18 ≤ _
    nlinarith [hc true]

private theorem odd_prefix_memory {m u : ℕ} (q : Odd.State m) (src dest : ℕ → ℕ)
    (hf : FixedTables src) (hraw : OddColors q src) (hh : Headers m u src)
    (hyf : ∀ a < base m 24, Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust a → dest a = src a) :
    Odd.FourChoiceRAM.PrefixRAM.Memory (odd m u).cross q u dest := by
  have harea := quadratic_span m 1 (by decide)
  simp only [one_mul] at harea
  have hline : m ≤ pitch m := by simpa only [one_mul] using line_span m 1 (by decide)
  have hline₂ : 2 * m ≤ pitch m := line_span m 2 (by decide)
  have hgap : base m 0 + m * m ≤ base m 1 := span_le (by decide) harea
  have hzero : 0 < base m 0 :=
    Nat.add_pos_left (show 0 < fixedEnd from (show 4096 ≤ fixedEnd from by unfold fixedEnd; exact Nat.le_add_left ..).trans_lt' (by decide : 0 < 4096)) _
  have hbig {p : ℕ} (hp : base m 1 ≤ p) : Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust p :=
    .inr (hgap.trans hp)
  have hsmall {p : ℕ} (hp : p < base m 0) : Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust p := .inl hp
  have hk (s : ℕ) (hn : 1 ≤ s) (hs : s < 24) (i : ℕ) (hi : i < pitch m) :
      dest (base m s + i) = src (base m s + i) :=
    hyf _ ((Nat.add_lt_add_left hi _).trans_le (span_le hs le_rfl))
      (hbig ((base_mono m hn).trans (Nat.le_add_right ..)))
  have hk₂ (i : Fin m) (b : Bool) : 2 * i.val + b.toNat < pitch m := by
    cases b <;> simp <;> have := i.isLt <;> omega
  have hz := hyf 0 (hzero.trans_le (base_mono m (by decide))) (hsmall hzero)
  refine ⟨?_, ?_, ?_, ?_, hz.trans hf.zero⟩
  · change dest (base m 6) = _
    have hp : 0 < pitch m := poly_span m 1 (by nlinarith)
    have he := hk 6 (by decide) (by decide) 0 hp
    rw [Nat.add_zero] at he
    exact he.trans hraw.pivot
  · intro i b
    rw [show (odd m u).cross.rows + 2 * i.val + b.toNat = base m 2 + (2 * i.val + b.toNat) by change _ + _ + _ = _ + (_ + _); exact Nat.add_assoc .. ]
    exact (hk 2 (by decide) (by decide) _ (hk₂ i b)).trans (by simpa only [Nat.add_assoc] using hraw.rows i b)
  · intro i b
    rw [show (odd m u).cross.cols + 2 * i.val + b.toNat = base m 3 + (2 * i.val + b.toNat) by change _ + _ + _ = _ + (_ + _); exact Nat.add_assoc .. ]
    exact (hk 3 (by decide) (by decide) _ (hk₂ i b)).trans (by simpa only [Nat.add_assoc] using hraw.cols i b)
  · intro i
    exact (hk 7 (by decide) (by decide) _ (i.isLt.trans_le hline)).trans (hh.parity i)

set_option maxHeartbeats 800000 in
private theorem odd_prefix_ready {m u : ℕ} (q : Odd.State m) (x : Data 431) (y : Data 22)
    (o : OddRegisters q x) (hf : FixedTables x.mem) (hraw : OddColors q x.mem)
    (hh : Headers m u x.mem) (hodd : OddHeaders m x.mem) (hm : 0 < m)
    (hyr : y.regs = (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs)
    (hyf : ∀ a < base m 24, Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust a → y.mem a = x.mem a) :
    Odd.FourChoiceRAM.PrefixRAM.Input (odd m u).cross (wordWidth m) u (base m 33) (odd m u).prefixHeader q y := by
  have harea := quadratic_span m 1 (by decide)
  simp only [one_mul] at harea
  have hline : m ≤ pitch m := by simpa only [one_mul] using line_span m 1 (by decide)
  have hline₂ : 2 * m ≤ pitch m := line_span m 2 (by decide)
  have hgap : base m 0 + m * m ≤ base m 1 := span_le (by decide) harea
  have hbelow {s t : ℕ} (h : s < t) : base m s < base m t := base_lt h
  have hzero : 0 < base m 0 :=
    Nat.add_pos_left (show 0 < fixedEnd from (show 4096 ≤ fixedEnd from by unfold fixedEnd; exact Nat.le_add_left ..).trans_lt' (by decide : 0 < 4096)) _
  have hbig {p : ℕ} (hp : base m 1 ≤ p) : Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust p :=
    .inr (hgap.trans hp)
  have h56 : 56 ≤ pitch m := poly_span m _ (by nlinarith)
  have hL (s : ℕ) (hs : s < 40) (i : ℕ) (hi : i ≤ pitch m) :
      Fits (wordWidth m) (base m s + i) := addr_fits hm (within hs hi)
  have hey (i : Fin 22) : y.regs i = (x.comap Odd.FourChoiceRAM.SolverRAM.prefixBank).regs i := congrFun hyr i
  refine ⟨odd_prefix_memory q x.mem y.mem hf hraw hh hyf,
    (hey _).trans o.pflag, (hey _).trans o.pzero, (hey _).trans o.pone, (hey _).trans o.pout,
    (hey _).trans o.pbase0, (hey _).trans o.plim0, (hey _).trans o.pbase1, (hey _).trans o.plim1,
    ?_, span_le (by decide) hline₂, span_le (by decide) hline₂,
    span_le (by decide) hline, hbelow (by decide), hzero.trans (hbelow (by decide)),
    hL 33 (by decide) _ (line_span m 7 (by decide)), ?_, ?_⟩
  · intro b; cases b <;> exact span_le (by decide) h56
  · intro i _
    exact prefix_move_fit hm (q none none) i
  · intro i hi
    apply (hodd.cross (q none none) i hi).frame
    intro p hlo hhi
    have hs : 22 + (q none none).toNat < 24 := by cases q none none <;> decide
    have hb := span_le (m := m) hs h56
    change p < base m (22 + (q none none).toNat) + i * 8 + 8 at hhi
    exact hyf _ (show p < base m 24 by omega) (hbig ((base_mono m (by omega : 1 ≤ 22 + (q none none).toNat)).trans
      ((Nat.le_add_right ..).trans hlo)))

set_option maxHeartbeats 2000000 in
theorem odd_ready {m u : ℕ} (q : Odd.State m) (x : Data 431)
    (hu : 0 < u) (hu64 : 64 ≤ u) (hw : wide u ≤ m) (hlog : wide u ≤ 2 * m.log2)
    (hb : m.log2 + 1 ≤ 2 * dense u)
    (r : CoreRegisters m u (x.comap Odd.FourChoiceRAM.SolverRAM.coreBank))
    (e : MoveRegisters m u (x.comap Odd.FourChoiceRAM.SolverRAM.emitBank)) (o : OddRegisters q x)
    (hf : FixedTables x.mem) (hraw : OddColors q x.mem) (hh : Headers m u x.mem) (ht : TailCells m u x.mem)
    (hmove : MoveHeaders m u x.mem) (hodd : OddHeaders m x.mem) :
    Odd.FourChoiceRAM.SolverRAM.Input (odd m u) (wordWidth m) q hu x := by
  have hm := (EmitRAM.wide_pos hu).trans_le hw
  have harea := quadratic_span m 1 (by decide)
  simp only [one_mul] at harea
  have hline : m ≤ pitch m := by simpa only [one_mul] using line_span m 1 (by decide)
  have hline₂ : 2 * m ≤ pitch m := line_span m 2 (by decide)
  have hbelow {s t : ℕ} (h : s < t) : base m s < base m t := base_lt h
  have hgap : base m 0 + m * m ≤ base m 1 := span_le (by decide) harea
  have hfixed : fixedEnd = base m 0 := by simp [base]
  have hL (s : ℕ) (hs : s < 40) (i : ℕ) (hi : i ≤ pitch m) :
      Fits (wordWidth m) (base m s + i) :=
    addr_fits hm ((span_le hs hi).trans (Nat.le_add_right ..))
  have hzero : 0 < base m 0 := by
    rw [← hfixed]
    unfold fixedEnd
    omega
  have hbig {p : ℕ} (hp : base m 1 ≤ p) : Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust p :=
    .inr (hgap.trans hp)
  have hsmall {p : ℕ} (hp : p < base m 0) : Odd.FourChoiceRAM.SolverRAM.InputFrame m (odd m u).adjust p := .inl hp
  have hspace : Odd.FourChoiceRAM.AdjustRAM.Space (wordWidth m) m (odd m u).adjust := by
    refine ⟨.inr hgap, hL 1 (by decide) _ harea, .inr (hgap.trans (base_mono m (by decide))),
      hL 4 (by decide) _ hline, .inr (hgap.trans (base_mono m (by decide))), hL 5 (by decide) _ hline,
      .inr (hgap.trans (base_mono m (by decide))), hL 7 (by decide) _ hline, ?_, hL 0 (by decide) _ harea⟩
    change oddTable + 1024 ≤ base m 0
    rw [← hfixed]
    unfold oddTable fixedEnd
    omega
  refine ⟨⟨o.adjust, o.az, hspace, hraw.raw, hraw.packedRows, hraw.packedCols, hh.parity, hf.odd⟩,
    ?_, ?_, span_le (by decide) hline, ?_, rfl, ?_, ?_⟩
  · intro y hyr hya hyf
    exact core_ready _ y (r.congr hyr) hu hu64 hw hlog
      (hf.frame (fun p hp => hyf p (hsmall (hfixed ▸ hp)))) hya
      (hh.frame (fun p hp => hyf p (hbig ((base_mono m (by decide)).trans hp))))
      (fun k t htu c hcu => (hyf _ (hbig
        (le_trans (base_mono m (by decide : 1 ≤ 13)) (by unfold TailTablesRAM.tableBase; omega)))).trans
        (ht k t htu c hcu))
  · intro y hyr hyf
    exact odd_prefix_ready q x y o hf hraw hh hodd hm hyr hyf
  · intro p c i j
    exact (plane_slot_lt (p, c) i j).trans (hbelow (by decide))
  · exact span_le (s := 32) (t := 33) (by decide) hline₂
  · intro y hyr hyd hyf hyp hyplane
    exact emit_ready _ y hu hw hlog hb x.mem hf hh hmove (e.congr hyr)
      (fun p hp h => hyf p h (hbig ((base_mono m (by decide)).trans hp)))
      (hyf 0 (hzero.trans_le (base_mono m (by decide))) (hsmall hzero))
      hyp hyplane hyd (Nat.le_add_right ..)
      (Nat.add_le_add_left ((Odd.FourChoiceRAM.PrefixRAM.word_length q u).trans (by omega)) _)

end Rubik.Flat.FourChoice.RAMLayout
