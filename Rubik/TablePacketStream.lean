module

public import Rubik.TablePacketRAM
public import Rubik.RAMRegisterHeader
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Append table packets in a given order while keeping one output cursor. -/

@[expose] public section

namespace Rubik.Cube.TablePacketStream

open Cslib.WordRAM

def bank (i : Fin 16) : Fin 19 := Fin.castLE (by decide) i
def cursor : Fin 19 := 16
def limit : Fin 19 := 17
def one : Fin 19 := 18
abbrev dest : Fin 19 := bank TablePacketRAM.dest

structure Item (m : ℕ) where
  slot : ℕ
  first : Fin (m + 1)
  second : Fin (m + 1)

def fields {m : ℕ} (table : ℕ) (i : Item m) : List (Fin 19 × ℕ) :=
  [(bank TablePacketRAM.key, i.slot), (bank TablePacketRAM.table, table),
    (bank (TablePacketRAM.bank ReferenceMovesRAM.first), i.first.val),
    (bank (TablePacketRAM.bank ReferenceMovesRAM.second), i.second.val),
    (bank TablePacketRAM.zero, 0), (bank TablePacketRAM.one, 1),
    (bank (TablePacketRAM.bank ReferenceMovesRAM.stride), 18)]

def registers : List (Fin 19) := (fields 0 (⟨0, 0, 0⟩ : Item 0)).map Prod.fst

def code : Code .standard 19 := RAMRegisterHeader.stream cursor limit one registers (TablePacketRAM.code.rename bank)

def word {m : ℕ} (ref : Item m → List (Move 2)) (i : Item m) : List (Move m) :=
  (ref i).map (mapMove (instantiateDepth i.first i.second))

structure PacketRead {m : ℕ} (mem : ℕ → ℕ) (base out offset : ℕ) (i : Item m) (ref : List (Move 2)) : Prop where
  slotBelow : i.slot < out
  rowBelow : base + offset + 1 + ref.length ≤ out
  key : mem i.slot = offset
  count : mem (base + offset) = ref.length
  encoded : Block.HoldsList (base + offset + 1) (ref.map ColumnTurnsRAM.encodeMove) mem

theorem PacketRead.frame {m : ℕ} {mem before : ℕ → ℕ} {base out offset : ℕ} {i : Item m} {ref : List (Move 2)}
    (h : PacketRead before base out offset i ref) (hf : ∀ a < out, mem a = before a) :
    PacketRead mem base out offset i ref := by
  refine ⟨h.slotBelow, h.rowBelow, (hf _ h.slotBelow).trans h.key, (hf _ (by have := h.rowBelow; omega)).trans h.count, ?_⟩
  apply h.encoded.frame
  intro a _ ha
  rw [List.length_map] at ha
  exact hf a (ha.trans_le h.rowBelow)

private theorem exec_item {m w out base offset : ℕ} (i : Item m) (ref : Item m → List (Move 2)) (x : Data 19)
    (hr : ∀ p ∈ fields base i, x.regs p.1 = p.2) (ho : out ≤ x.regs dest)
    (hread : PacketRead x.mem base out offset i (ref i))
    (hspace : Fits w (x.regs dest + (ref i).length)) (hval : Fits w (18 * (m + 1))) :
    ∃ y, ExecWithin w (TablePacketRAM.code.rename bank) x y (16 * (ref i).length + 7) ∧
      Block.HoldsList (x.regs dest) ((word ref i).map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs dest = x.regs dest + (word ref i).length ∧
      y.regs cursor = x.regs cursor ∧ y.regs limit = x.regs limit ∧ y.regs one = x.regs one ∧
      ∀ a < x.regs dest, y.mem a = x.mem a := by
  let fs := fields base i
  have hv (j : Fin 7) : x.regs fs[j.val].1 = fs[j.val].2 := hr _ (List.getElem_mem (by exact j.isLt))
  have hregs : TablePacketRAM.Registers (x.comap bank) i.slot base i.first i.second :=
    ⟨hv 0, hv 1, hv 2, hv 3, hv 4, hv 5, hv 6⟩
  obtain ⟨y, hy, ⟨hw, hyout, hyf⟩, hyRegs⟩ := ExecWithin.rename_post (Fin.castLE_injective (by decide : 16 ≤ 19))
    (TablePacketRAM.exec i.first i.second (ref i) (x.comap bank) hregs rfl hread.key hread.count
      hread.encoded (hread.rowBelow.trans ho) hspace hval)
  have hctrl (r : Fin 19) (hr : 16 ≤ r.val) : y.regs r = x.regs r := by
    apply hyRegs
    intro j hj
    have h := congrArg Fin.val hj
    change j.val = r.val at h
    have := j.isLt
    omega
  change y.regs dest = x.regs dest + (ref i).length at hyout
  exact ⟨y, hy, hw, by simpa only [word, List.length_map] using hyout,
    hctrl _ (by decide), hctrl _ (by decide), hctrl _ (by decide), fun a ha => hyf a (.inl ha)⟩

theorem exec {m w out table desc bound : ℕ} (items : List (Item m))
    (refs : Item m → List (Move 2)) (offset : Item m → ℕ) (x : Data 19)
    (hc : x.regs cursor = desc) (hn : x.regs limit = desc + items.length * registers.length)
    (h1 : x.regs one = 1) (hd : x.regs dest = out)
    (hheaders : ∀ k : Fin items.length,
      Block.HoldsList (desc + k.val * registers.length) ((fields table (items.get k)).map Prod.snd) x.mem)
    (hbelow : desc + items.length * registers.length ≤ out)
    (hp : ∀ i ∈ items, PacketRead x.mem table out (offset i) i (refs i))
    (hlen : ∀ i ∈ items, (refs i).length ≤ bound)
    (hspace : Fits w (out + items.length * bound)) (hval : Fits w (18 * (m + 1))) :
    let words := items.flatMap (word refs)
    ∃ y, ExecWithin w code x y ((16 * bound + 24) * items.length + 2) ∧
      Block.HoldsList out (words.map ColumnTurnsRAM.encodeMove) y.mem ∧ y.regs dest = out + words.length ∧
      words.length ≤ items.length * bound ∧ ∀ a < out, y.mem a = x.mem a := by
  let n := items.length
  let packets (k : ℕ) := (items.take k).flatMap (word refs)
  let fs (k : Fin items.length) := fields table (items.get k)
  let P (k : ℕ) (z : Data 19) := Block.HoldsList out ((packets k).map ColumnTurnsRAM.encodeMove) z.mem ∧
    z.regs dest = out + (packets k).length ∧ (packets k).length ≤ k * bound ∧ ∀ a < out, z.mem a = x.mem a
  let remaining (k : ℕ) := (16 * bound + 24) * (n - k)
  have hcost (j : ℕ) (hj : j < n) :
      2 * registers.length + 3 + (16 * bound + 7) + remaining (j + 1) ≤ remaining j := by
    change 17 + (16 * bound + 7) + (16 * bound + 24) * (n - (j + 1)) ≤ (16 * bound + 24) * (n - j)
    rw [show n - j = (n - (j + 1)) + 1 by omega, Nat.mul_succ]
    omega
  have hmem (k : Fin items.length) (z : Data 19) (hz : P k.val z) :
      Block.HoldsList (desc + k.val * registers.length) ((fs k).map Prod.snd) z.mem := by
    apply (hheaders k).frame
    intro a _ ha
    apply hz.2.2.2
    change a < desc + k.val * registers.length + registers.length at ha
    rw [Nat.add_assoc, ← Nat.succ_mul] at ha
    exact ha.trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt) _).trans hbelow)
  have hbody (k : Fin items.length) (z a : Data 19) (hz : P k.val z) (ham : a.mem = z.mem)
      (har : ∀ j, j ≠ cursor → j ∉ registers → a.regs j = z.regs j)
      (hv : ∀ p ∈ fs k, a.regs p.1 = p.2) :
      ∃ y, ExecWithin w (TablePacketRAM.code.rename bank) a y (16 * bound + 7) ∧ P (k.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs limit = a.regs limit ∧ y.regs one = a.regs one := by
    let i := items.get k
    have hio := hlen i (List.get_mem ..)
    have haout : a.regs dest = out + (packets k.val).length := (har dest (by decide) (by decide)).trans hz.2.1
    have hframe (a' : ℕ) (ha' : a' < out) : a.mem a' = x.mem a' := (congrFun ham a').trans (hz.2.2.2 _ ha')
    have hfits : Fits w (a.regs dest + (refs i).length) := hspace.of_le (by
      rw [haout]
      have hh := hz.2.2.1
      have hnext := Nat.mul_le_mul_right bound k.isLt
      rw [Nat.succ_mul] at hnext
      omega)
    obtain ⟨y, hy, hw, hyo, hyc, hys, hyone, hyf⟩ := exec_item i refs a hv (by omega)
      ((hp i (List.get_mem ..)).frame hframe) hfits hval
    have hnext : packets (k.val + 1) = packets k.val ++ word refs i := by
      unfold packets
      rw [List.take_add, List.drop_eq_getElem_cons k.isLt, List.take_succ_cons, List.take_zero]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, i]
      rfl
    have ht := Nat.add_le_add_right (Nat.mul_le_mul_left 16 hio) 7
    refine ⟨y, hy.mono ht, ⟨?_, ?_, ?_, ?_⟩, hyc, hys, hyone⟩
    · rw [hnext, List.map_append]
      have he : Block.HoldsList out ((packets k.val).map ColumnTurnsRAM.encodeMove) y.mem := by
        apply hz.1.frame
        intro ad _ had
        rw [List.length_map] at had
        exact (hyf ad (had.trans_le haout.ge)).trans (congrFun ham ad)
      exact he.append (by simpa only [List.length_map, ← haout] using hw)
    · rw [hnext, List.length_append, ← Nat.add_assoc, ← haout]
      exact hyo
    · rw [hnext, List.length_append, word, List.length_map, Nat.succ_mul]
      exact Nat.add_le_add hz.2.2.1 hio
    · intro ad had
      exact (hyf ad (by omega)).trans (hframe ad had)
  have hstart : P 0 x := by simp [P, packets, hd, Block.holdsList_nil]
  obtain ⟨y, hy, hW, hD, hN, hF⟩ := RAMRegisterHeader.exec_stream (w := w) cursor limit one registers
    (TablePacketRAM.code.rename bank) fs P (fun _ => 16 * bound + 7) remaining x
    (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
    (hspace.of_le (hbelow.trans (Nat.le_add_right ..))) hcost hmem
    (fun j z a hz hm _ _ _ hr hv => hbody j z a hz hm hr hv) (by decide) (by decide) hstart hc hn h1
  refine ⟨y, ?_, ?_, ?_, ?_, hF⟩
  · simpa only [code, remaining, Nat.sub_zero, n] using hy
  · simpa only [packets, List.take_length] using hW
  · simpa only [packets, List.take_length] using hD
  · simpa only [packets, List.take_length] using hN

end Rubik.Cube.TablePacketStream
