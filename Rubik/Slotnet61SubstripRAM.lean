module

public import Rubik.Slotnet61BlockRecords
public import Rubik.Slotnet61BlockEmission
public import Rubik.Slotnet61EmitTime
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Gather and sort an entire sub-strip's mask records, keep the outside
columns, and then append its encoded moves. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.SubstripRAM

open Cslib.WordRAM StripEmission RunEmission
open Cslib.Algorithms.WordRAM.RadixSort (timeBound)

def recordBank (r : Fin 43) : Fin 95 := Fin.castLE (by decide) r
def movesBank (r : Fin 52) : Fin 95 := Fin.natAdd 43 r
abbrev resultEnd : Fin 95 := recordBank (BlockRecords.filterBank StripOutsideColumnsRAM.endAddr)
abbrev recordStart : Fin 95 := movesBank (RunEmission.runBank StripTurnsRAM.source)
abbrev count : Fin 95 := movesBank (RunEmission.runBank StripTurnsRAM.limit)

def setCount : Code .standard 95 := ram[count ← resultEnd - recordStart]

def code (t : OneTurnStage) : Code .standard 95 :=
  .seq (BlockRecords.code.rename recordBank) (.seq setCount ((blockCode t).rename movesBank))

private theorem record_injective : Function.Injective recordBank := Fin.castLE_injective (by decide)

private theorem moves_injective : Function.Injective movesBank := by
  intro a b he
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private theorem banks_disjoint (i : Fin 43) (j : Fin 52) : recordBank i ≠ movesBank j := by
  intro he
  have h := congrArg Fin.val he
  change i.val = 43 + j.val at h
  have := i.isLt
  omega

def stripLayout (h first m src sentinel count : ℕ) : StripTurnsRAM.Layout :=
  ⟨h, first, m, src, count, sentinel⟩

def room (m h : ℕ) (t : OneTurnStage) : ℕ :=
  2 * t.baseline.length * (h + 1) + (runTemplate t).length * ((h + 2) * m)

def cost (m h keyBits : ℕ) : ℕ :=
  timeBound m keyBits + (1375 * h + 2473) * m + 5252 * (h + 1) + 12

theorem native_cost_le_for (t : OneTurnStage) (l : StripTurnsRAM.Layout) (keys : List ℕ)
    (keyBits : ℕ) (hcols : keys.length ≤ l.cols)
    (hB : t.baseline.length ≤ 202) (hK : (runTemplate t).length ≤ 105) :
    StripRecordsRAM.prepareTime l.height l.cols + timeBound l.cols keyBits + 15 * l.cols + 4 +
        blockTime l t keys ≤
      cost l.cols l.height keyBits := by
  have hbase : 2 * t.baseline.length * (13 * l.height + 12) ≤ 5252 * (l.height + 1) := by
    calc
      _ ≤ (2 * 202) * (13 * l.height + 12) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hB)
      _ ≤ _ := by omega
  have hrun := (StripTurnsRAM.budget_le_of_length l (runTemplate t) keys hK).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcols) 2)
  change StripTurnsRAM.budget l (runTemplate t) (runs l.cols keys) ≤ _ at hrun
  calc
    _ ≤ StripRecordsRAM.prepareTime l.height l.cols + timeBound l.cols keyBits + 15 * l.cols + 4 +
          (5252 * (l.height + 1) + ((2446 + 1365 * l.height) * l.cols + 2) + 4) :=
      Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add hbase hrun) 4) _
    _ = _ := by unfold cost StripRecordsRAM.prepareTime; ring

theorem native_cost_le (i : Fin 61) (frame : ℕ) (l : StripTurnsRAM.Layout) (keys : List ℕ)
    (keyBits : ℕ) (hcols : keys.length ≤ l.cols) :
    StripRecordsRAM.prepareTime l.height l.cols + timeBound l.cols keyBits + 15 * l.cols + 4 +
        blockTime l (SlotnetColumnFrame.framedStage (stageAt i) frame) keys ≤
      cost l.cols l.height keyBits := by
  let t := SlotnetColumnFrame.framedStage (stageAt i) frame
  have hB : t.baseline.length ≤ 202 := by
    have h₀ := (stageWord_limits i).1
    have h₁ := SlotnetColumnFrame.framedStage_baseline_length (stageAt i) frame
    change t.baseline.length ≤ _ at h₁
    omega
  apply native_cost_le_for t l keys keyBits hcols hB
  have hk := (stageWord_limits i).2
  simp only [runTemplate, List.length_append, List.length_singleton, undo_length, t,
    SlotnetColumnFrame.framedStage]
  omega

theorem exec {w m h first target d W k start tmp src stage keyBits mask sentinel : ℕ}
    (x : Data 95) (rows : Fin h ↪ Fin m) (t : OneTurnStage)
    (hm : 0 < m) (hrows : ∀ i, (rows i).val = first + i.val)
    (hSort : BlockRecords.SortRegisters (x.comap recordBank) h m start tmp stage keyBits)
    (hFilter : BlockRecords.FilterRegisters (x.comap recordBank) m d W k src)
    (hRow : RunTurnsRAM.Registers (rowLayout h first mask m src) ((x.comap movesBank).comap RunEmission.rowBank))
    (hDest : (x.comap movesBank).regs rowDest = target) (hMask : Fits w mask)
    (hbits : ∀ i < h, mask.testBit i = true)
    (hRun : StripTurnsRAM.Registers (stripLayout h first m src sentinel 0)
      ((x.comap movesBank).comap RunEmission.runBank))
    (hCursor : ((x.comap movesBank).comap RunEmission.runBank).regs StripTurnsRAM.cursor = 0)
    (hFits : StripTurnsRAM.FitsLayout w (stripLayout h first m src sentinel m))
    (hsep : start + h * m ≤ tmp) (hsep' : tmp + 2 * m ≤ src) (hsepOut : src + m ≤ target)
    (hAddr : Fits w (start + (h + 1) * m)) (hSpace : Fits w (target + room m h t))
    (hKey : Fits w (2 ^ h * m)) (hKeyBits : 2 ^ h * m ≤ 2 ^ keyBits) (hBitFit : Fits w keyBits)
    (hSentinel : 2 ^ h ≤ sentinel)
    (hData : ∀ a, start ≤ a → a < start + h * m → Fits w (x.mem a)) :
    let f := StripRecordsRAM.hit (rows := h) (cols := m) x.mem start stage
    ∃ y keys, ExecWithin w (code t) x y
      (StripRecordsRAM.prepareTime h m + timeBound m keyBits + 15 * m + 4 +
        blockTime (stripLayout h first m src sentinel keys.length) t keys) ∧
      keys.Perm ((BlockRecords.outside m d W k).map (stripRecord f)) ∧ keys.Pairwise (· < ·) ∧
      Block.HoldsList target ((blockMoves rows t keys).map ColumnTurnsRAM.encodeMove) y.mem ∧
      (y.comap movesBank).regs rowDest = target + (blockMoves rows t keys).length ∧
      (blockMoves rows t keys).length ≤ room m h t ∧
      ∀ a, (a < tmp ∨ src + m ≤ a) →
        (a < target ∨ target + (blockMoves rows t keys).length ≤ a) → y.mem a = x.mem a := by
  obtain ⟨a, ha, ⟨keys, hk, hperm, hsorted, hEnd, hFrame⟩, haReg⟩ :=
    ExecWithin.rename_post record_injective
      (BlockRecords.exec (x.comap recordBank) hm hSort hFilter hsep hsep' hAddr (hSpace.of_le (by omega))
        hKey hKeyBits hBitFit hData)
  let l := stripLayout h first m src sentinel keys.length
  have hlen : keys.length ≤ m := by
    rw [hperm.length_eq, List.length_map]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
  have haRegs (r : Fin 52) : (a.comap movesBank).regs r = (x.comap movesBank).regs r :=
    haReg _ (fun i => banks_disjoint i r)
  change a.regs resultEnd = src + keys.length at hEnd
  have hStart : a.regs recordStart = src := (haRegs _).trans hRun.2.2.2.1
  let b := a.set count keys.length
  have hb : ExecWithin w setCount a b 1 := by
    have hf : Fits w keys.length := hSpace.of_le (by omega)
    have he : a.regs resultEnd - a.regs recordStart = keys.length := by rw [hEnd, hStart]; omega
    unfold setCount
    ram_eval [b, he, hf]
  have hbRegs (r : Fin 52) (hr : r ≠ RunEmission.runBank StripTurnsRAM.limit) :
      (b.comap movesBank).regs r = (x.comap movesBank).regs r := by
    have hne : movesBank r ≠ count := fun h => hr (moves_injective h)
    simp only [b, Data.comap_regs, Data.set_regs, Function.update_of_ne hne]
    exact haRegs r
  have hbRow : RunTurnsRAM.Registers (rowLayout h first mask m src)
      ((b.comap movesBank).comap RunEmission.rowBank) := by
    have hreg (r : Fin 18) :
        ((b.comap movesBank).comap RunEmission.rowBank).regs r =
          ((x.comap movesBank).comap RunEmission.rowBank).regs r := by
      apply hbRegs
      intro h
      have he := congrArg Fin.val h
      change r.val = 18 + StripTurnsRAM.limit.val at he
      have := r.isLt
      omega
    exact ⟨(hreg _).trans hRow.1, (hreg _).trans hRow.2.1, (hreg _).trans hRow.2.2.1,
      (hreg _).trans hRow.2.2.2.1, (hreg _).trans hRow.2.2.2.2.1, (hreg _).trans hRow.2.2.2.2.2⟩
  have hbRun (r : Fin 34) (hr : r ≠ StripTurnsRAM.limit) :
      ((b.comap movesBank).comap RunEmission.runBank).regs r =
        ((x.comap movesBank).comap RunEmission.runBank).regs r := by
    apply hbRegs
    intro he
    have h := congrArg Fin.val he
    change 18 + r.val = 18 + StripTurnsRAM.limit.val at h
    exact hr (Fin.ext (Nat.add_left_cancel h))
  have hLimit : ((b.comap movesBank).comap RunEmission.runBank).regs StripTurnsRAM.limit = keys.length := by
    change b.regs count = _
    simp [b]
  have hbR : StripTurnsRAM.Registers l ((b.comap movesBank).comap RunEmission.runBank) :=
    ⟨(hbRun _ (by decide)).trans hRun.1, (hbRun _ (by decide)).trans hRun.2.1,
      (hbRun _ (by decide)).trans hRun.2.2.1, (hbRun _ (by decide)).trans hRun.2.2.2.1,
      hLimit, (hbRun _ (by decide)).trans hRun.2.2.2.2.2⟩
  have hbDest : (b.comap movesBank).regs rowDest = target :=
    (hbRegs _ (by decide)).trans hDest
  have hsize (n : ℕ) (hn : n ∈ keys) : n / m < l.sentinel := by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp hn)
    rw [stripRecord_mask]
    exact (Network.pack _).isLt.trans_le hSentinel
  have hf : StripTurnsRAM.FitsLayout w l :=
    ⟨hm, hFits.inputEnd.of_le (Nat.add_le_add_left hlen _), hFits.rowMove, hFits.colMove, hFits.sentinel⟩
  have hrRoom : blockRoom l t keys ≤ room m h t := by
    unfold blockRoom room
    change (2 * t.baseline.length * (h + 1) + StripTurnsRAM.room l (runTemplate t) (runs l.cols keys)) ≤ _
    exact Nat.add_le_add_left
      ((StripTurnsRAM.room_le l (runTemplate t) keys).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (h + 2) hlen))) _
  have hbSpace : Fits w (target + blockRoom l t keys) := hSpace.of_le (Nat.add_le_add_left hrRoom _)
  obtain ⟨y, hy, ⟨hyWords, hyDest, hylen, hyFrame⟩, _⟩ := ExecWithin.rename_post moves_injective
    (exec_block l rows (b.comap movesBank) t keys hm rfl rfl hrows hbits hbRow hbDest hMask hbR
      ((hbRun _ (by decide)).trans hCursor) rfl hk hsorted hsize hf
      (by change src + keys.length ≤ target; omega) hbSpace)
  have htime := ha.seq (hb.seq hy)
  refine ⟨y, keys, htime.mono (by change _ ≤ StripRecordsRAM.prepareTime h m + timeBound m keyBits + 15 * m + 4 + blockTime l t keys; omega), hperm, hsorted, hyWords, hyDest, hylen.trans hrRoom, ?_⟩
  intro v hwv hov
  exact (hyFrame v hov).trans (hFrame v hwv)

theorem block_action {m h d W k first base : ℕ} (hm : 2 ≤ m) (rows : Fin h ↪ Fin m)
    (scramble : List (Move m)) (alphabet : Fin IntegerScores.letters → EvenWires)
    (sample : Fin m → Fin IntegerScores.letters) (i : Fin 61) (before : ℕ) (mem : ℕ → ℕ)
    (hrows : ∀ j, (rows j).val = first + j.val) (hstrip : ∀ j, (rows j).val / W = k)
    (hcolors : ∀ r c : Fin m, r ≠ c →
      (mem (base + (r.val * m + c.val))).testBit i.val =
        choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i) c.succ r.succ)
    (keys : List ℕ)
    (hp : keys.Perm ((BlockRecords.outside m d W k).map
      (stripRecord (StripRecordsRAM.hit (rows := h) (cols := m) mem (base + first * m) i.val))))
    (hs : keys.Pairwise (· < ·)) :
    let t := SlotnetColumnFrame.framedStage (stageAt i) before
    eval permutation (blockMoves rows t keys) =
      eval permutation (groupedStripWord t (allRows rows) (groups rows keys)) := by
  let t := SlotnetColumnFrame.framedStage (stageAt i) before
  have hshape : OneTurnStage.Projection.ReferenceShape t :=
    SlotnetColumnFrame.framedStage_shape _ _
      (OneTurnStage.Projection.checked_depths _ (physicalStages_checked _ (stageAt_mem i)))
  have hcols : List.Disjoint (allRows rows) ((BlockRecords.outside m d W k).map Fin.succ) := by
    intro a ha hc
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hc
    have hc' : c.val < d ∧ c.val / W ≠ k := of_decide_eq_true (List.mem_filter.mp hc).2
    rw [← he] at ha
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((mem_depthList _ _).mp ha)
    exact hc'.2 (hj ▸ hstrip j)
  change eval permutation (blockMoves rows t keys) = _
  rw [blockMoves_eval]
  apply stripMoves_eval hm rows (BlockRecords.outside m d W k) t hshape hcols
  · exact (physical_reference_idle _ (stageAt_mem i)).2
  · exact BlockRecords.fromRouteMasks rows scramble alphabet sample i mem hrows hstrip hcolors keys hp
  · exact hs

def sortedKeys {m h : ℕ} (d W k start stage : ℕ) (mem : ℕ → ℕ) : List ℕ :=
  ((BlockRecords.outside m d W k).map
    (stripRecord (StripRecordsRAM.hit (rows := h) (cols := m) mem start stage))).mergeSort (· ≤ ·)

theorem keys_eq {m h d W k start stage : ℕ} {mem : ℕ → ℕ} (keys : List ℕ)
    (hp : keys.Perm ((BlockRecords.outside m d W k).map
      (stripRecord (StripRecordsRAM.hit (rows := h) (cols := m) mem start stage))))
    (hs : keys.Pairwise (· < ·)) :
    keys = sortedKeys (m := m) (h := h) d W k start stage mem := by
  let xs := (BlockRecords.outside m d W k).map
    (stripRecord (StripRecordsRAM.hit (rows := h) (cols := m) mem start stage))
  have hperm := hp.trans (List.mergeSort_perm xs (· ≤ ·)).symm
  exact hperm.eq_of_pairwise' (hs.imp Nat.le_of_lt) (List.pairwise_mergeSort' _ xs)

end Rubik.Cube.Slotnet61.SubstripRAM
