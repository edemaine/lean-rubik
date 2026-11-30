module

public import Rubik.Slotnet61RepairTemplate
public import Rubik.Slotnet61RoutePass
public import Rubik.Slotnet61GridEnumeration
public import Rubik.TablePacketStream
public import Rubik.Slotnet59Bound
import Mathlib.Tactic

/-! Select and emit the fixed repairs for the remaining within-strip orbits. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RepairRAM

open Cslib.WordRAM IntegerScores

attribute [local irreducible] letters OrbitLookup.tableLength

def pairs (m d W : ℕ) : Finset (Fin m × Fin m) :=
  (Slotnet59.sameStripPairs m W).filter fun p => p.1.val < d ∧ p.2.val < d

theorem pair_shape {m d W : ℕ} {p : Fin m × Fin m} (h : p ∈ pairs m d W) :
    p.1 ≠ p.2 ∧ p.1.val / W = p.2.val / W ∧ p.1.val < d ∧ p.2.val < d := by
  simp only [pairs, Slotnet59.sameStripPairs, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
    true_and] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Scan the depth pairs in increasing order of first depth, then second depth. -/
def pairList (m d W : ℕ) : List (Fin m × Fin m) :=
  ((List.finRange m).product (List.finRange m)).filter fun (a, b) =>
    decide (a ≠ b ∧ a.val / W = b.val / W ∧ a.val < d ∧ b.val < d)

@[simp] theorem mem_pairList {m d W : ℕ} {p : Fin m × Fin m} :
    p ∈ pairList m d W ↔ p ∈ pairs m d W := by
  obtain ⟨a, b⟩ := p
  simp [pairList, pairs, Slotnet59.sameStripPairs, and_assoc]

theorem pairList_nodup (m d W : ℕ) : (pairList m d W).Nodup :=
  ((List.nodup_finRange m).product (List.nodup_finRange m)).filter _

theorem pairList_length (m d W : ℕ) : (pairList m d W).length = (pairs m d W).card := by
  rw [← List.toFinset_card_of_nodup (pairList_nodup m d W)]
  congr 1
  ext p
  simp

theorem pairs_card_le {m d W : ℕ} (hW : 0 < W) : (pairs m d W).card ≤ m * W :=
  (Finset.card_filter_le _ _).trans (Slotnet59.sameStripPairs_card m W hW)

def keyOf {m : ℕ} (q : State m) (sample : Fin m → Fin letters) (p : Fin m × Fin m) : OrbitLookup.Key :=
  OrbitLookup.query (decide (p.2 < p.1)) (sample p.1) (sample p.2) (CenterPlanRAM.cellColors q p.1 p.2)

def offset (key : OrbitLookup.Key) : ℕ := 145 * key.index

/-- One length followed by space for up to 144 turns per lookup key. -/
def templateWords : ℕ := 145 * OrbitLookup.tableLength

theorem forKey_length_le (alphabet : Fin letters → EvenWires) (key : OrbitLookup.Key) :
    (RepairTemplate.forKey alphabet key).length ≤ 144 := by
  unfold RepairTemplate.forKey
  split
  · exact (RepairTemplate.repair_correct _).1
  · simp

structure PacketMemory {K : Type} (ptr : K → ℕ) (ref : K → List (Move 2))
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  count : ∀ key, mem (base + ptr key) = (ref key).length
  encoded : ∀ key, Block.HoldsList (base + ptr key + 1)
    ((ref key).map ColumnTurnsRAM.encodeMove) mem

abbrev TemplateMemory (alphabet : Fin letters → EvenWires) :=
  PacketMemory offset (RepairTemplate.forKey alphabet)

def item {m : ℕ} (source : ℕ) (p : Fin m × Fin m) : TablePacketStream.Item m :=
  ⟨source + (p.2.val * m + p.1.val), p.1.succ, p.2.succ⟩

def pairOf {m : ℕ} (packet : TablePacketStream.Item m) : Option (Fin m × Fin m) :=
  if h₁ : packet.first ≠ 0 then
    if h₂ : packet.second ≠ 0 then some (packet.first.pred h₁, packet.second.pred h₂) else none
  else none

@[simp] theorem pairOf_item {m : ℕ} (source : ℕ) (p : Fin m × Fin m) : pairOf (item source p) = some p := by
  simp [pairOf, item]

noncomputable def refs {m : ℕ} (q : State m) (alphabet : Fin letters → EvenWires)
    (sample : Fin m → Fin letters) (packet : TablePacketStream.Item m) : List (Move 2) :=
  (pairOf packet).elim [] fun p => RepairTemplate.forKey alphabet (keyOf q sample p)

def offsets {m : ℕ} (values : OrbitLookup.Key → ℕ) (q : State m)
    (sample : Fin m → Fin letters) (packet : TablePacketStream.Item m) : ℕ :=
  (pairOf packet).elim 0 fun p => values (keyOf q sample p)

theorem refs_item {m : ℕ} (q : State m) (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters)
    (source : ℕ) (p : Fin m × Fin m) :
    refs q alphabet sample (item source p) = RepairTemplate.forKey alphabet (keyOf q sample p) :=
  congrArg (fun x => x.elim [] (fun p => RepairTemplate.forKey alphabet (keyOf q sample p))) (pairOf_item source p)

theorem offsets_item {m : ℕ} (values : OrbitLookup.Key → ℕ) (q : State m)
    (sample : Fin m → Fin letters) (source : ℕ) (p : Fin m × Fin m) :
    offsets values q sample (item source p) = values (keyOf q sample p) :=
  congrArg (fun x => x.elim 0 (fun p => values (keyOf q sample p))) (pairOf_item source p)

def items (m d W source : ℕ) : List (TablePacketStream.Item m) :=
  (pairList m d W).map (item source)

noncomputable def repairWord {m : ℕ} (d W : ℕ) (q : State m)
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) : List (Move m) :=
  (pairList m d W).flatMap fun p =>
    RepairTemplate.instantiate p.1.succ p.2.succ (RepairTemplate.forKey alphabet (keyOf q sample p))

theorem repairWord_length_le {m d W : ℕ} (hW : 0 < W) (q : State m)
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) :
    (repairWord d W q alphabet sample).length ≤ 144 * (m * W) := by
  have hl (xs : List (Fin m × Fin m)) :
      (xs.flatMap fun p => RepairTemplate.instantiate p.1.succ p.2.succ
        (RepairTemplate.forKey alphabet (keyOf q sample p))).length ≤ 144 * xs.length := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ,
        RepairTemplate.instantiate, List.length_map]
      exact (Nat.add_le_add (forKey_length_le alphabet (keyOf q sample p)) ih).trans_eq (Nat.add_comm ..)
  refine (hl _).trans ?_
  rw [pairList_length]
  exact Nat.mul_le_mul_left _ (pairs_card_le hW)

theorem item_words_eq {m : ℕ} (d W source : ℕ) (q : State m)
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) :
    (items m d W source).flatMap (TablePacketStream.word (refs q alphabet sample)) = repairWord d W q alphabet sample := by
  simp only [items, repairWord, List.flatMap_map]
  apply congrArg (fun f => (pairList m d W).flatMap f)
  funext p
  simp only [TablePacketStream.word, refs, pairOf_item, Option.elim_some, RepairTemplate.instantiate]
  rfl

private theorem cell_lt {m : ℕ} (p : Fin m × Fin m) : p.2.val * m + p.1.val < m * m :=
  (show p.2.val * m + p.1.val < (p.2.val + 1) * m by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left p.1.isLt _).trans_le (Nat.mul_le_mul_right _ p.2.isLt)

private theorem packet_end_le {index length limit : ℕ} (hk : index < limit) (hl : length ≤ 144) :
    145 * index + 1 + length ≤ 145 * limit := by
  calc
    _ ≤ 145 * index + 145 := by omega
    _ = 145 * (index + 1) := (Nat.mul_succ ..).symm
    _ ≤ _ := Nat.mul_le_mul_left 145 hk

private theorem template_end_le (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key) :
    offset k + 1 + (RepairTemplate.forKey alphabet k).length ≤ templateWords :=
  packet_end_le k.index_lt (forKey_length_le alphabet k)

attribute [local irreducible] offset templateWords RepairTemplate.forKey

private theorem row_end_le {base index count width limit : ℕ} (h : index + 1 + count ≤ width)
    (hb : base + width ≤ limit) : base + index + 1 + count ≤ limit := by omega

theorem PacketMemory.frame {K : Type} {ptr : K → ℕ} {ref : K → List (Move 2)}
    {table limit : ℕ} {mem memory : ℕ → ℕ}
    (h : PacketMemory ptr ref table mem) (hf : ∀ a < limit, memory a = mem a)
    (ha : ∀ k, table + ptr k + 1 + (ref k).length ≤ limit) :
    PacketMemory ptr ref table memory := by
  refine ⟨?_, ?_⟩
  · intro k
    have hk : table + ptr k < limit := by have := ha k; omega
    exact (hf _ hk).trans (h.count k)
  · intro k
    apply (h.encoded k).frame
    intro a _ hlt
    rw [List.length_map] at hlt
    exact hf a (hlt.trans_le (ha k))

theorem template_frame {alphabet : Fin letters → EvenWires} {table limit : ℕ} {mem memory : ℕ → ℕ}
    (h : TemplateMemory alphabet table mem) (hf : ∀ a < limit, memory a = mem a)
    (hb : table + templateWords ≤ limit) : TemplateMemory alphabet table memory :=
  h.frame hf (fun k => row_end_le (template_end_le alphabet k) hb)

private theorem packet_congr {m : ℕ} {mem : ℕ → ℕ} {base out offset offset' : ℕ}
    {i : TablePacketStream.Item m} {ref ref' : List (Move 2)}
    (hi : offset' = offset) (hr : ref' = ref)
    (h : TablePacketStream.PacketRead mem base out offset i ref) :
    TablePacketStream.PacketRead mem base out offset' i ref' :=
  hi.symm ▸ hr.symm ▸ h

private theorem mappedWord_pair {m : ℕ} (values : OrbitLookup.Key → ℕ) (q : State m)
    (sample : Fin m → Fin letters) (p : Fin m × Fin m) :
    RoutePass.mappedWord q values sample (p.2.val * m + p.1.val) = values (keyOf q sample p) :=
  RoutePass.mappedWord_at q values sample p.2 p.1

theorem prepare_packet {m out base source : ℕ} (q : State m) (alphabet : Fin letters → EvenWires)
    (sample : Fin m → Fin letters) (p : Fin m × Fin m) (mem : ℕ → ℕ)
    (hptr : ∀ j < m * m, mem (source + j) = RoutePass.mappedWord q offset sample j)
    (htable : TemplateMemory alphabet base mem)
    (hsource : source + m * m ≤ out) (hbase : base + templateWords ≤ out) :
    TablePacketStream.PacketRead mem base out (offsets offset q sample (item source p))
      (item source p) (refs q alphabet sample (item source p)) := by
  apply packet_congr (offsets_item offset q sample source p) (refs_item q alphabet sample source p)
  have hs : (item source p).slot < out := (Nat.add_lt_add_left (cell_lt p) source).trans_le hsource
  have hk : mem (item source p).slot = offset (keyOf q sample p) :=
    (hptr _ (cell_lt p)).trans (mappedWord_pair offset q sample p)
  exact ⟨hs, row_end_le (template_end_le alphabet _) hbase, hk, htable.count _, htable.encoded _⟩

def routeBank (i : Fin 30) : Fin 49 := Fin.castLE (by decide) i
def packetBank (i : Fin 19) : Fin 49 := ⟨30 + i.val, by omega⟩

abbrev dest : Fin 49 := packetBank TablePacketStream.dest

def code : Code .standard 49 :=
  .seq (RoutePass.code.rename routeBank) (TablePacketStream.code.rename packetBank)

theorem items_length_le (m d W source : ℕ) : (items m d W source).length ≤ m * m := by
  rw [items, List.length_map, pairList_length]
  exact (Finset.card_le_univ _).trans_eq (by rw [Fintype.card_prod, Fintype.card_fin])

theorem items_length_le_strip {m d W source : ℕ} (hW : 0 < W) : (items m d W source).length ≤ m * W := by
  simpa only [items, List.length_map, pairList_length] using pairs_card_le (m := m) (d := d) hW

set_option maxRecDepth 4096 in
theorem exec {m d W w raw ranks pointers source out table desc : ℕ} (q : State m)
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) (x : Data 49)
    (hr : RoutePass.Registers (x.comap routeBank) m raw ranks source pointers)
    (hc : x.regs (routeBank RoutePass.cursor) = 0)
    (hCursor : x.regs (packetBank TablePacketStream.cursor) = desc)
    (hLimit : x.regs (packetBank TablePacketStream.limit) =
      desc + (items m d W source).length * TablePacketStream.registers.length)
    (hOne : x.regs (packetBank TablePacketStream.one) = 1) (hDest : x.regs dest = out)
    (hRaw : raw + 24 * (m * m) ≤ source) (hRanks : ranks + m ≤ source)
    (hPointers : pointers + OrbitLookup.tableLength ≤ source)
    (hTable : table + templateWords ≤ source)
    (hDesc : desc + (items m d W source).length * TablePacketStream.registers.length ≤ source)
    (hSource : source + m * m ≤ out) (hSpace : Fits w (out + 144 * (m * m)))
    (hMove : Fits w (18 * (m + 1))) (hColors : CenterPlanRAM.InputColors raw q x.mem)
    (hSample : ∀ j : Fin m, x.mem (ranks + j.val) = (sample j).val)
    (hKeys : ∀ k : OrbitLookup.Key, x.mem (pointers + k.index) = offset k)
    (hTemplate : TemplateMemory alphabet table x.mem)
    (hHeaders : ∀ k : Fin (items m d W source).length,
      Block.HoldsList (desc + k.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields table ((items m d W source).get k)).map Prod.snd) x.mem) :
    ∃ y, ExecWithin w code x y (2532 * (m * m) + 4) ∧
      Block.HoldsList out ((repairWord d W q alphabet sample).map ColumnTurnsRAM.encodeMove) y.mem ∧
      y.regs dest = out + (repairWord d W q alphabet sample).length ∧
      (repairWord d W q alphabet sample).length ≤ (items m d W source).length * 144 ∧
      ∀ a < out, a < source ∨ source + m * m ≤ a → y.mem a = x.mem a := by
  have houtFit : Fits w out := hSpace.of_le (Nat.le_add_right ..)
  have hrouteFit : Fits w (source + m * m) := houtFit.of_le hSource
  obtain ⟨z, hz, ⟨hOffsets, hFrame⟩, hzRegs⟩ :=
    ExecWithin.rename_post (Fin.castLE_injective (by decide : 30 ≤ 49))
      (RoutePass.exec_values q offset sample (x.comap routeBank) hr hc hRaw hRanks
        (.inl hPointers) (hrouteFit.of_le (hPointers.trans (Nat.le_add_right ..))) hrouteFit hColors hSample hKeys)
  have hReg (r : Fin 19) : (z.comap packetBank).regs r = (x.comap packetBank).regs r := by
    apply hzRegs
    intro j he
    have h := congrArg Fin.val he
    change j.val = 30 + r.val at h
    have := j.isLt
    omega
  have hBelow : source ≤ out := (Nat.le_add_right ..).trans hSource
  have hPres (a : ℕ) (ha : a < source) : z.mem a = x.mem a := hFrame a (.inl ha)
  have hTemplate' := template_frame hTemplate hPres hTable
  have hHeaders' (k : Fin (items m d W source).length) :
      Block.HoldsList (desc + k.val * TablePacketStream.registers.length)
        ((TablePacketStream.fields table ((items m d W source).get k)).map Prod.snd) z.mem := by
    apply (hHeaders k).frame
    intro a _ ha
    change a < desc + k.val * TablePacketStream.registers.length + TablePacketStream.registers.length at ha
    rw [Nat.add_assoc, ← Nat.succ_mul] at ha
    exact hPres a (ha.trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _ k.isLt) _).trans hDesc))
  have hPackets (i : TablePacketStream.Item m) (hi : i ∈ items m d W source) :
      TablePacketStream.PacketRead z.mem table out (offsets offset q sample i) i (refs q alphabet sample i) ∧
        (refs q alphabet sample i).length ≤ 144 := by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hi
    refine ⟨prepare_packet q alphabet sample p z.mem hOffsets hTemplate' hSource (hTable.trans hBelow), ?_⟩
    exact (congrArg List.length (refs_item q alphabet sample source p)).le.trans
      (forKey_length_le alphabet (keyOf q sample p))
  let n := (items m d W source).length
  have hn := items_length_le m d W source
  have hPacketSpace : Fits w (out + n * 144) := hSpace.of_le (by
    rw [Nat.mul_comm 144]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _)
  have hInj : Function.Injective packetBank := fun a b h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  obtain ⟨y, hy, ⟨hw, hDest', hLen, hFrame'⟩, _⟩ := ExecWithin.rename_post hInj
    (TablePacketStream.exec (items m d W source) (refs q alphabet sample) (offsets offset q sample) (z.comap packetBank)
      ((hReg _).trans hCursor) ((hReg _).trans hLimit) ((hReg _).trans hOne) ((hReg _).trans hDest)
      hHeaders' (hDesc.trans hBelow) (fun i hi => (hPackets i hi).1) (fun i hi => (hPackets i hi).2) hPacketSpace hMove)
  rw [item_words_eq] at hw hDest' hLen
  refine ⟨y, ?_, hw, hDest', hLen, fun a ha hf => (hFrame' a ha).trans (hFrame a hf)⟩
  exact (hz.seq hy).mono (by omega)

end Rubik.Cube.Slotnet61.RepairRAM
