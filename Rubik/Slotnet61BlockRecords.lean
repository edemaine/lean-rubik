module

public import Rubik.StripOutsideColumnsRAM
public import Rubik.Slotnet61GridEnumeration
public import Rubik.Slotnet61RunGroups
public import Rubik.Slotnet61RoutePass
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Prepare, radix-sort, and retain the outside columns of a sub-strip. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.BlockRecords

open Cslib.WordRAM
open StripRecordsRAM (hit prepareTime)
open Cslib.Algorithms.WordRAM.RadixSort (len src dst bits passes timeBound)

def outside (m d W k : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun c => decide (c.val < d ∧ c.val / W ≠ k)

def retained (keys : List ℕ) (m d W k : ℕ) : List ℕ :=
  keys.filter (StripOutsideColumnsRAM.keep m d W k)

theorem correct {h m d W k : ℕ} (f : Fin h → Fin m → Bool) (keys : List ℕ)
    (hp : keys.Perm (stripRecords f)) (hs : keys.Pairwise (· ≤ ·)) :
    (retained keys m d W k).Perm ((outside m d W k).map (stripRecord f)) ∧
      (retained keys m d W k).Pairwise (· < ·) := by
  have hn : (stripRecords f).Nodup := by
    apply (List.nodup_finRange m).map
    intro a b hab
    apply Fin.ext
    rw [← stripRecord_column f a, hab, stripRecord_column f b]
  have hstrict : keys.Pairwise (· < ·) := by
    have hnd := hp.nodup_iff.mpr hn
    clear hp
    induction keys with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      obtain ⟨hl, hs'⟩ := List.pairwise_cons.mp hs
      obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd
      exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_ne (hl b hb)
        (fun e => hne (e ▸ hb)), ih hs' hnd'⟩
  refine ⟨?_, hstrict.filter _⟩
  have he : retained (stripRecords f) m d W k = (outside m d W k).map (stripRecord f) := by
    rw [retained, stripRecords, List.filter_map, outside]
    have he : StripOutsideColumnsRAM.keep m d W k ∘ stripRecord f =
        fun c => decide (c.val < d ∧ c.val / W ≠ k) := by
      funext c
      simp only [Function.comp_apply, StripOutsideColumnsRAM.keep, stripRecord_column]
    rw [he]
  exact (hp.filter _).trans (List.Perm.of_eq he)

def sortBank (r : Fin 28) : Fin 43 := Fin.castLE (by decide) r
def filterBank (r : Fin 15) : Fin 43 := Fin.natAdd 28 r

private theorem sort_injective : Function.Injective sortBank := Fin.castLE_injective (by decide)
private theorem filter_injective : Function.Injective filterBank := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem sort_ne_filter (a : Fin 28) (b : Fin 15) : sortBank a ≠ filterBank b := by
  intro he
  have h := congrArg Fin.val he
  change a.val = 28 + b.val at h
  have := a.isLt
  omega

abbrev sortedSource : Fin 43 := sortBank (StripRecordsRAM.Sorted.sortBank src)
abbrev filterSource : Fin 43 := filterBank StripOutsideColumnsRAM.source

def setSource : Code .standard 43 := .op (.copy filterSource sortedSource)

def code : Code .standard 43 :=
  .seq (StripRecordsRAM.Sorted.code.rename sortBank)
    (.seq setSource (StripOutsideColumnsRAM.code.rename filterBank))

def SortRegisters (x : Data 43) (h m start tmp t keyBits : ℕ) : Prop :=
  let a := x.comap sortBank
  a.regs (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.column) = 0 ∧
  a.regs (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.input) = start ∧
  a.regs (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.output) = tmp ∧
  a.regs (StripRecordsRAM.Sorted.prepareBank (StripRecordsRAM.bank StripMaskRAM.limit)) = h ∧
  a.regs (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.columns) = m ∧
  a.regs (StripRecordsRAM.Sorted.prepareBank (StripRecordsRAM.bank StripMaskRAM.stage)) = t ∧
  a.regs (StripRecordsRAM.Sorted.prepareBank StripRecordsRAM.constOne) = 1 ∧
  a.regs (StripRecordsRAM.Sorted.sortBank len) = m ∧
  a.regs (StripRecordsRAM.Sorted.sortBank src) = tmp ∧
  a.regs (StripRecordsRAM.Sorted.sortBank dst) = tmp + m ∧
  a.regs (StripRecordsRAM.Sorted.sortBank bits) = keyBits

def FilterRegisters (x : Data 43) (m d W k out : ℕ) : Prop :=
  let a := x.comap filterBank
  a.regs StripOutsideColumnsRAM.cursor = 0 ∧ a.regs StripOutsideColumnsRAM.dest = out ∧
  a.regs StripOutsideColumnsRAM.endAddr = out ∧ a.regs StripOutsideColumnsRAM.limit = m ∧
  a.regs StripOutsideColumnsRAM.side = m ∧ a.regs StripOutsideColumnsRAM.active = d ∧
  a.regs StripOutsideColumnsRAM.width = W ∧ a.regs StripOutsideColumnsRAM.strip = k ∧
  a.regs StripOutsideColumnsRAM.one = 1

/-- Build and sort the packed records for a block and compact to its outside
columns. Three temporary arrays of length `m` suffice. -/
theorem exec {w h m d W k start tmp out t keyBits : ℕ} (x : Data 43)
    (hm : 0 < m)
    (hreg : SortRegisters x h m start tmp t keyBits)
    (hfreg : FilterRegisters x m d W k out)
    (hsep : start + h * m ≤ tmp) (hout : tmp + 2 * m ≤ out)
    (haddresses : Fits w (start + (h + 1) * m)) (hspace : Fits w (out + m))
    (hkeys : Fits w (2 ^ h * m)) (hbits : 2 ^ h * m ≤ 2 ^ keyBits)
    (hbitFit : Fits w keyBits) (hdata : ∀ a, start ≤ a → a < start + h * m → Fits w (x.mem a)) :
    let f := hit (rows := h) (cols := m) x.mem start t
    ∃ y, ExecWithin w code x y (prepareTime h m + timeBound m keyBits + 15 * m + 3) ∧
      ∃ keys,
      Block.HoldsList out keys y.mem ∧
      keys.Perm ((outside m d W k).map (stripRecord f)) ∧ keys.Pairwise (· < ·) ∧
      y.regs (filterBank StripOutsideColumnsRAM.endAddr) = out + keys.length ∧
      ∀ a, a < tmp ∨ out + m ≤ a → y.mem a = x.mem a := by
  obtain ⟨hc, hstart, htmp, hheight, hm₁, hstage, h₁, hlen, hsrc, hdst, hb⟩ := hreg
  obtain ⟨hc', hdest, hend, hl, hside, hactive, hwidth, hstrip, hone⟩ := hfreg
  let f := hit (rows := h) (cols := m) x.mem start t
  have hmFit : Fits w m := hspace.of_le (by omega)
  have hpFit : Fits w (2 ^ h) := hkeys.of_le (Nat.le_mul_of_pos_right _ hm)
  have htwo : Fits w 2 := hspace.of_le (by omega)
  obtain ⟨a, ha, ⟨haMem, haPerm, haSorted, haSrc, haFrame⟩, haRegs⟩ :=
    ExecWithin.rename_post sort_injective
      (StripRecordsRAM.Sorted.exec (x.comap sortBank) hc hstart htmp hheight hm₁ hstage h₁
        hlen hsrc hdst hb hsep haddresses (hspace.of_le (by omega)) hpFit hkeys
        hbits hbitFit htwo hdata)
  let base := a.regs sortedSource
  let s := passes keyBits (stripRecords f)
  let b := a.set filterSource base
  have hcopy : ExecWithin w setSource a b 1 := ExecWithin.copy
  have hsr : base = tmp ∨ base = tmp + m := haSrc
  have haMem' : Block.HoldsList base s (b.comap filterBank).mem := haMem
  have hcount : s.length = m := (List.Perm.length_eq haPerm).trans (by simp [stripRecords])
  have hframe (r : Fin 15) (hr : r ≠ StripOutsideColumnsRAM.source) :
      (b.comap filterBank).regs r = (x.comap filterBank).regs r := by
    simp only [Data.comap_regs, b, Data.set_regs, filterSource,
      Function.update_of_ne (fun he => hr (filter_injective he))]
    exact haRegs _ (fun j => sort_ne_filter j r)
  have hregs : StripOutsideColumnsRAM.Registers (b.comap filterBank) base out s.length m d W k :=
    ⟨by simp [b, Data.comap, filterSource], (hframe _ (by decide)).trans hdest,
      (hframe _ (by decide)).trans (hl.trans hcount.symm), (hframe _ (by decide)).trans hside,
      (hframe _ (by decide)).trans hactive, (hframe _ (by decide)).trans hwidth,
      (hframe _ (by decide)).trans hstrip, (hframe _ (by decide)).trans hone⟩
  have hout' : base + s.length ≤ out := by rcases hsr with hh | hh <;> omega
  obtain ⟨y, hy, ⟨hyMem, hyEnd, hyFrame⟩, _⟩ := ExecWithin.rename_post filter_injective
    (StripOutsideColumnsRAM.exec (b.comap filterBank) s hregs
      ((hframe _ (by decide)).trans hc') ((hframe _ (by decide)).trans hend)
      hm hout' (by rwa [hcount]) hmFit haMem')
  let keys := retained s m d W k
  obtain ⟨hp, hs⟩ := correct f s haPerm haSorted
  have htime : ExecWithin w code x y (prepareTime h m + timeBound m keyBits + 15 * m + 3) := by
    unfold code
    exact (ha.seq (hcopy.seq hy)).mono (by omega)
  have hkLen : keys.length ≤ m := (List.length_filter_le _ _).trans_eq hcount
  refine ⟨y, htime, keys, hyMem, hp, hs, hyEnd, ?_⟩
  intro j hj
  have hf := hyFrame j (show j < out ∨ out + keys.length ≤ j by omega)
  change y.mem j = a.mem j at hf
  rw [hf]
  apply haFrame
  simp only [Block.mem_footprint, Block.Owns]
  omega

/-- The row-major mask buffer yields the exact column keys of this
sub-strip after the sample moves. -/
theorem fromMasks {m h d W k first base : ℕ} (rows : Fin h ↪ Fin m)
    (choice : Fin (m + 1) → Fin (m + 1) → Bool) (i : Fin 61) (mem : ℕ → ℕ)
    (hrows : ∀ j, (rows j).val = first + j.val)
    (hstrip : ∀ j, (rows j).val / W = k)
    (hmasks : ∀ r c : Fin m, r ≠ c →
      (mem (base + (r.val * m + c.val))).testBit i.val =
        choice c.succ r.succ)
    (keys : List ℕ)
    (hp : keys.Perm ((outside m d W k).map
      (stripRecord (hit (rows := h) (cols := m) mem (base + first * m) i.val)))) :
    keys.Perm ((outside m d W k).map (stripRecord fun j c =>
      choice c.succ (rows j).succ)) := by
  apply hp.trans (List.Perm.of_eq ?_)
  apply List.map_congr_left
  intro c hc
  have hc' : c.val / W ≠ k := of_decide_eq_true (List.mem_filter.mp hc).2 |>.2
  apply congrArg (fun mask : BitVec h => mask.toNat * m + c.val)
  apply congrArg Network.pack
  funext j
  have hne : rows j ≠ c := fun hh => hc' (hh ▸ hstrip j)
  unfold hit
  have haddr : base + first * m + c.val + j.val * m = base + ((rows j).val * m + c.val) := by
    rw [hrows j]
    ring
  rw [haddr]
  exact hmasks _ _ hne

theorem fromRouteMasks {m h d W k first base : ℕ} (rows : Fin h ↪ Fin m)
    (scramble : List (Move m)) (alphabet : Fin IntegerScores.letters → EvenWires)
    (sample : Fin m → Fin IntegerScores.letters) (i : Fin 61) (mem : ℕ → ℕ)
    (hrows : ∀ j, (rows j).val = first + j.val)
    (hstrip : ∀ j, (rows j).val / W = k)
    (hmasks : ∀ r c : Fin m, r ≠ c →
      (mem (base + (r.val * m + c.val))).testBit i.val =
        choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i) c.succ r.succ)
    (keys : List ℕ)
    (hp : keys.Perm ((outside m d W k).map
      (stripRecord (hit (rows := h) (cols := m) mem (base + first * m) i.val)))) :
    keys.Perm ((outside m d W k).map (stripRecord fun j c =>
      choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i) c.succ (rows j).succ)) :=
  fromMasks rows (choicesFor (scramble ++ sampleRows (alphabet ∘ sample)) (stageAt i)) i mem
    hrows hstrip hmasks keys hp

end Rubik.Cube.Slotnet61.BlockRecords
