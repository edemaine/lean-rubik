module

public import Rubik.RunGeometry
public import Rubik.StripTurnsRAM
public import Rubik.StripWorkspace
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Route a strip's orbit colors and emit its encoded physical move word. -/

@[expose] public section

namespace Rubik.Cube.CenterStripRAM

open Cslib.WordRAM StripEmission Network
open Cslib.Algorithms.WordRAM.RadixSort (src passes)
open StripRecordsRAM.Sorted (sortBank)

def routeBank (r : Fin 45) : Fin 79 := Fin.castLE (by decide) r
def emitBank (r : Fin 34) : Fin 79 := Fin.natAdd 45 r

private theorem routeBank_injective : Function.Injective routeBank := Fin.castLE_injective (by decide)

private theorem emitBank_injective : Function.Injective emitBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem banks_disjoint (r : Fin 45) (s : Fin 34) : routeBank r ≠ emitBank s := by
  intro h
  have hv := congrArg Fin.val h
  change r.val = 45 + s.val at hv
  omega

abbrev sortedSource : Fin 79 := routeBank (Permnet61StripRAM.recordsBank (sortBank src))
abbrev emitSource : Fin 79 := emitBank StripTurnsRAM.source
abbrev emitCursor : Fin 79 := emitBank StripTurnsRAM.cursor

def handoff : Code .standard 79 := ram[emitCursor ← #0; emitSource ← sortedSource]

def code (w : List (Move 2)) : Code .standard 79 :=
  .seq (Permnet61StripRAM.code.rename routeBank) (.seq handoff ((StripTurnsRAM.code w).rename emitBank))

def EmitRegisters (l : Permnet61StripRAM.Layout) (b out : ℕ) (x : Data 34) : Prop :=
  x.regs StripTurnsRAM.height = l.rows ∧ x.regs StripTurnsRAM.firstRow = b ∧
  x.regs StripTurnsRAM.cols = l.cols ∧ x.regs StripTurnsRAM.limit = l.cols ∧
  x.regs StripTurnsRAM.sentinel = 2 ^ l.rows ∧ x.regs StripTurnsRAM.dest = out

def emitLayout (l : Permnet61StripRAM.Layout) (b input : ℕ) : StripTurnsRAM.Layout :=
  ⟨l.rows, b, l.cols, input, l.cols, 2 ^ l.rows⟩

def outputCapacity (l : Permnet61StripRAM.Layout) : ℕ := 40 * ((l.rows + 2) * l.cols)

def workspace (l : Permnet61StripRAM.Layout) : ℕ := l.workspace + outputCapacity l

def cost (l : Permnet61StripRAM.Layout) : ℕ := l.cost + (951 + 520 * l.rows) * l.cols + 4

def moves (l : Permnet61StripRAM.Layout) (b : ℕ) (w : List (Move 2)) (keys : List ℕ) : List ℕ :=
  StripTurnsRAM.outputWords (emitLayout l b 0) w (runs l.cols keys)

/-- One execution routes raw orbit colors, sorts their column masks, and writes
the complete encoded turn sequence. Input and lookup-table memory are read only. -/
theorem exec {W b out : ℕ} (l : Permnet61StripRAM.Layout) (x : Data 79)
    (q : ℕ → Fin 24 → Network.Color) (w : List (Move 2))
    (hr : Permnet61StripRAM.RoutingRegisters l ((x.comap routeBank).comap Permnet61StripRAM.routeBank))
    (hc : Permnet61StripRAM.RecordRegisters l ((x.comap routeBank).comap Permnet61StripRAM.recordsBank))
    (he : EmitRegisters l b out (x.comap emitBank))
    (hcolorEnd : l.colors + 24 * l.count ≤ l.masks) (hspace : l.masks + l.workspace ≤ l.table)
    (htableFit : Fits W (l.table + 6 ^ 24)) (hwidth : Fits W (2 ^ l.rows))
    (hkey : Fits W (2 ^ l.rows * l.cols)) (hcompare : 2 ^ l.rows * l.cols ≤ 2 ^ l.keyBits)
    (hkeyBits : Fits W l.keyBits)
    (hcolor : ∀ j < l.count, ∀ k : Fin 24, x.mem (l.colors + 24 * j + k.val) = (q j k).val)
    (htable : ∀ k < 6 ^ 24, x.mem (l.table + k) = orbitRoutingTable k)
    (hq : ∀ j < l.count, Reorders orbitTarget (q j))
    (hcols : 0 < l.cols) (hb : b + l.rows ≤ l.cols)
    (hmoves : Fits W (18 * (l.cols + 1))) (hw : w.length ≤ 40)
    (hd : l.table + 6 ^ 24 ≤ out) (hout : Fits W (out + outputCapacity l)) :
    let hit := Permnet61StripRAM.stageMask l q
    let keys := passes l.keyBits (stripRecords hit)
    let word := moves l b w keys
    ∃ y, ExecWithin W (code w) x y (cost l) ∧
      keys.Perm (stripRecords hit) ∧ keys.Pairwise (· < ·) ∧
      Block.HoldsList out word y.mem ∧ word.length ≤ outputCapacity l ∧
      y.regs (emitBank StripTurnsRAM.dest) = out + word.length ∧
      ∀ a, (a < l.masks ∨ l.masks + l.workspace ≤ a) ∧
        (a < out ∨ out + word.length ≤ a) → y.mem a = x.mem a := by
  let hit := Permnet61StripRAM.stageMask l q
  let records := stripRecords hit
  let keys := passes l.keyBits records
  obtain ⟨u, hu, ⟨huKeys, hup, hus, huloc, _, huMemory⟩, hregs⟩ :=
    ExecWithin.rename_post routeBank_injective
      (Permnet61StripRAM.exec_with_location l (x.comap routeBank) q hr hc hcolorEnd hspace
        htableFit hwidth hkey hcompare hkeyBits hcolor htable hq)
  let input := u.regs sortedSource
  change Block.HoldsList input keys u.mem at huKeys
  change keys.Perm records at hup
  change keys.Pairwise (· ≤ ·) at hus
  change input = l.records ∨ input = l.records + l.cols at huloc
  have hinputEnd : input + l.cols ≤ l.masks + l.workspace := by
    rcases huloc with hl | hl <;> rw [hl] <;>
      unfold Permnet61StripRAM.Layout.records Permnet61StripRAM.Layout.workspace <;> omega
  let v := (u.set emitCursor 0).set emitSource input
  have hv : ExecWithin W handoff u v 2 := by
    unfold handoff
    have hzero : Fits W 0 := hwidth.of_le (Nat.zero_le _)
    ram_eval [v, input, hzero]
  have huEmit : (u.comap emitBank).regs = (x.comap emitBank).regs := by
    funext s
    exact hregs (emitBank s) (fun r => banks_disjoint r s)
  have huRegs : EmitRegisters l b out (u.comap emitBank) := by
    unfold EmitRegisters at he ⊢
    rwa [huEmit]
  obtain ⟨uh, ub, uc, ul, us, ud⟩ := huRegs
  let el := emitLayout l b input
  have hvRegs : StripTurnsRAM.Registers el (v.comap emitBank) := by
    exact ⟨by simpa +decide [v, el, emitLayout, Data.comap, emitBank] using uh,
      by simpa +decide [v, el, emitLayout, Data.comap, emitBank] using ub,
      by simpa +decide [v, el, emitLayout, Data.comap, emitBank] using uc,
      by simp +decide [v, el, emitLayout, Data.comap, emitBank],
      by simpa +decide [v, el, emitLayout, Data.comap, emitBank] using ul,
      by simpa +decide [v, el, emitLayout, Data.comap, emitBank] using us⟩
  have hlen : keys.length = l.cols := by simpa [records, stripRecords] using hup.length_eq
  have hbits (k : ℕ) (hk : k ∈ keys) : k / l.cols < 2 ^ l.rows := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hup.mem_iff.mp hk)
    rw [stripRecord_mask]
    exact (Network.pack (fun i => hit i j)).isLt
  have hfitEl : StripTurnsRAM.FitsLayout W el :=
    ⟨hcols, htableFit.of_le (show input + l.cols ≤ l.table + 6 ^ 24 by omega),
      hmoves.of_le (by dsimp [el, emitLayout]; omega), hmoves, hwidth⟩
  have hsep : el.source + el.limit ≤ out := by
    change input + l.cols ≤ out
    omega
  have hroom : StripTurnsRAM.room el w (runs l.cols keys) ≤ outputCapacity l := by
    refine (StripTurnsRAM.room_le el w keys).trans ?_
    rw [hlen]
    exact Nat.mul_le_mul_right _ hw
  obtain ⟨y, hy, ⟨_, _, hyDest, hyStore, hyMem⟩, _⟩ :=
    ExecWithin.rename_post emitBank_injective
      (StripTurnsRAM.exec el w (v.comap emitBank) keys hvRegs
        (by simp +decide [v, Data.comap, emitBank])
        (by simpa +decide [v, Data.comap, emitBank] using ud) hlen huKeys hus hbits hfitEl hsep
        (hout.of_le (Nat.add_le_add_left hroom _)))
  let vals := moves l b w keys
  have hval : vals = StripTurnsRAM.outputWords el w (runs l.cols keys) := rfl
  have htime := StripTurnsRAM.budget_le el w keys hw
  rw [hlen] at htime
  change StripTurnsRAM.budget el w (runs l.cols keys) ≤ (951 + 520 * l.rows) * l.cols + 2 at htime
  have hstep : ExecWithin W (code w) x y (cost l) := by
    have hemit : ExecWithin W ((StripTurnsRAM.code w).rename emitBank) v y
        (StripTurnsRAM.budget el w (runs l.cols keys)) := hy
    unfold code
    apply (hu.seq (hv.seq (hemit.mono htime))).mono
    unfold cost
    omega
  refine ⟨y, hstep, hup, strictly_sorted_records hit hup hus, ?_, ?_, ?_, ?_⟩
  · change Block.HoldsList out vals y.mem
    exact hyStore
  · change vals.length ≤ outputCapacity l
    rw [hval]
    exact (StripTurnsRAM.outputWords_length_le el w _).trans hroom
  · exact hyDest
  · intro a ha
    exact (hyMem a ha.2).trans (huMemory a ha.1)


/-- The pipeline output agrees with the previously verified physical
rectangle stage on every diagonal-free input strip. -/
theorem moves_eq_emit (l : Permnet61StripRAM.Layout) (b : ℕ)
    (rows : Fin l.rows ↪ Fin l.cols) (hb : ∀ a, (rows a).val = b + a.val)
    (hm : 0 < l.cols) (net : CertifiedSchedule)
    (t : {t : StageTemplate // t ∈ net.templates})
    (hit : Fin l.rows → Fin l.cols → Bool) (hdiag : ∀ a, hit a (rows a) = false)
    (keys : List ℕ) (hp : keys.Perm (stripRecords hit)) (hs : keys.Pairwise (· < ·)) :
    moves l b t.val.word keys =
      (emit (net.realize l.cols t) rows keys).map ColumnTurnsRAM.encodeMove := by
  rw [emit_eq_batch_of_no_diagonal net t rows hit hdiag keys hp]
  unfold moves StripTurnsRAM.outputWords
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro r hr
  exact RunTurnsRAM.templateWords_eq_batch rows b 0 hb hm hs hr t.val.word

theorem workspace_le (l : Permnet61StripRAM.Layout) (h : l.rows ≤ Nat.log2 (l.cols + 1)) :
    workspace l ≤ 41 * (l.cols * (Nat.log2 (l.cols + 1) + 2)) := by
  have ht := Permnet61StripRAM.workspace_le l h
  have ho : outputCapacity l ≤ 40 * (l.cols * (Nat.log2 (l.cols + 1) + 2)) := by
    unfold outputCapacity
    rw [Nat.mul_comm l.cols]
    gcongr
  unfold workspace
  omega

theorem stageCost_le (l : Permnet61StripRAM.Layout) (hw : 0 < l.rows) (hwm : l.rows ≤ l.cols)
    (hlog : Nat.log 2 (l.cols + 1) + 1 ≤ 4 * l.rows)
    (hbits : l.keyBits = stripWordWidth l.cols l.rows) :
    (l.cols / l.rows + 1) * cost l ≤ 4436 * l.cols ^ 2 := by
  have hroute := Permnet61StripRAM.stageCost_le l hw hwm hlog hbits
  have hm : 0 < l.cols := hw.trans_le hwm
  have hsmall : (951 + 520 * l.rows) * l.cols + 4 ≤ 1475 * l.rows * l.cols := by
    have ha := Nat.le_mul_of_pos_right (951 * l.cols) hw
    have hb := Nat.le_mul_of_pos_left l.cols hw
    have hc : 1 ≤ l.rows * l.cols := by omega
    rw [show (951 + 520 * l.rows) * l.cols = 951 * l.cols + 520 * (l.rows * l.cols) by ring,
      show 1475 * l.rows * l.cols = 1475 * (l.rows * l.cols) by ring]
    rw [show 951 * l.cols * l.rows = 951 * (l.rows * l.cols) by ring] at ha
    omega
  have hstrips : (l.cols / l.rows + 1) * l.rows ≤ 2 * l.cols := by
    have := Nat.div_mul_le_self l.cols l.rows
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hemit : (l.cols / l.rows + 1) * ((951 + 520 * l.rows) * l.cols + 4) ≤ 2950 * l.cols ^ 2 := by
    calc
      _ ≤ (l.cols / l.rows + 1) * (1475 * l.rows * l.cols) := Nat.mul_le_mul_left _ hsmall
      _ = (1475 * l.cols) * ((l.cols / l.rows + 1) * l.rows) := by ring
      _ ≤ (1475 * l.cols) * (2 * l.cols) := Nat.mul_le_mul_left _ hstrips
      _ = _ := by ring
  unfold cost
  rw [Nat.add_assoc, Nat.mul_add, show 4436 * l.cols ^ 2 = 1486 * l.cols ^ 2 + 2950 * l.cols ^ 2 by ring]
  exact Nat.add_le_add hroute hemit

end Rubik.Cube.CenterStripRAM
