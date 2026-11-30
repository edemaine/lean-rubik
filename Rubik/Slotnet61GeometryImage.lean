module

public import Rubik.Slotnet61CoreInput
import Mathlib.Tactic

/-! Shared read-only tables and a dimension-dependent image for the solver. -/

public section

namespace Rubik.Cube.Slotnet61.CoreRAM

open Cslib.WordRAM IntegerScores IntegerScores.DepthPass

attribute [local irreducible] letters OrbitLookup.tableLength RepairRAM.templateWords

private structure Section where
  base : ℕ
  size : ℕ
  value : ℕ → ℕ

private def Section.finish (s : Section) := s.base + s.size

private def image : List Section → ℕ → ℕ
  | [], _ => 0
  | s :: ss, a =>
    if s.base ≤ a ∧ a < s.finish then s.value (a - s.base) else image ss a

private theorem image_at (ss : List Section) (h : ss.Pairwise (fun a b => a.finish ≤ b.base))
    (s : Section) (hs : s ∈ ss) (i : ℕ) (hi : i < s.size) :
    image ss (s.base + i) = s.value i := by
  induction ss with
  | nil => simp at hs
  | cons a as ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · rw [image, ite_eq_left ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩, Nat.add_sub_cancel_left]
    · obtain ⟨hsep, htail⟩ := List.pairwise_cons.mp h
      have he := hsep s hs
      rw [image, ite_eq_right (by intro h; omega), ih htail hs]

private theorem ordered_cons (s t : Section) (ss : List Section) (h : s.finish ≤ t.base)
    (hrest : (t :: ss).Pairwise (fun a b => a.finish ≤ b.base)) :
    (s :: t :: ss).Pairwise (fun a b => a.finish ≤ b.base) :=
  List.pairwise_cons.mpr ⟨fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h
    · exact h.trans ((Nat.le_add_right ..).trans ((List.pairwise_cons.mp hrest).1 b hb)), hrest⟩

private def records {n : ℕ} (base stride : ℕ) (f : Fin n → List ℕ) : Section where
  base := base
  size := n * stride
  value a := if h : a / stride < n then (f ⟨a / stride, h⟩)[a % stride]?.getD 0 else 0

private theorem records_get {n s base : ℕ} (f : Fin n → List ℕ) (k : Fin n) (i : ℕ)
    (hlen : (f k).length = s) (hi : i < (f k).length) :
    k.val * s + i < (records base s f).size ∧ (records base s f).value (k.val * s + i) = (f k)[i] := by
  have hi' : i < s := hlen ▸ hi
  have hs : 0 < s := Nat.zero_lt_of_lt hi'
  have hq : (k.val * s + i) / s = k.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hi', Nat.zero_add]
  have hr : (k.val * s + i) % s = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi']
  refine ⟨?_, ?_⟩
  · change k.val * s + i < n * s
    exact (Nat.add_lt_add_left hi' _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ k.isLt)
  · simp only [records, hq, k.isLt, dite_true, hr, Fin.eta, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem records_hold {n s base : ℕ} (f : Fin n → List ℕ) (k : Fin n) (hlen : (f k).length = s)
    (mem : ℕ → ℕ) (hmem : ∀ j < (records base s f).size, mem (base + j) = (records base s f).value j) :
    Block.HoldsList (base + k.val * s) (f k) mem := by
  intro i
  obtain ⟨h, he⟩ := records_get (base := base) f k i.val hlen i.isLt
  change mem (base + k.val * s + i.val) = _
  rw [Nat.add_assoc]
  exact (hmem _ h).trans he

private noncomputable def headerRows {m : ℕ} (l : DepthPass.Layout m) (bs : List (SelectionBlock m)) (j : Fin m) : List ℕ :=
  [l.terms j, l.selectors j, termCount bs j]

private noncomputable def cacheValues {m u W : ℕ} (D : Finset (Fin m)) (rank : EvenWires ≃ Fin letters) : ℕ → ℕ :=
  Function.extend (fun p : {p : Entry m × EvenWires // p.1 ∈ entries (gridSelection u W D)} =>
    cacheIndex rank p.val.1 p.val.2)
    (fun p => unset p.val.1.stage ^ p.val.1.rows.card) (fun _ => 0)

private theorem cacheValues_at {m u W : ℕ} (hu : 0 < u) (D : Finset (Fin m)) (rank : EvenWires ≃ Fin letters)
    (e : Entry m) (he : e ∈ entries (gridSelection u W D)) (c : EvenWires) :
    cacheValues (u := u) (W := W) D rank (cacheIndex rank e c) = unset e.stage ^ e.rows.card := by
  have hinj : Function.Injective (fun p : {p : Entry m × EvenWires // p.1 ∈ entries (gridSelection u W D)} =>
      cacheIndex rank p.val.1 p.val.2) := fun a b hab =>
    Subtype.ext (cacheIndex_distinct hu D rank a.property b.property hab)
  exact hinj.extend_apply _ _ ⟨(e, c), he⟩

private def packetRow (ref : List (Move 2)) : List ℕ :=
  ref.length :: ref.map ColumnTurnsRAM.encodeMove

private noncomputable def templateRow (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key) : List ℕ :=
  packetRow (RepairTemplate.forKey alphabet k)

private theorem packet_memory_of_rows {K : Type} (ptr : K → ℕ) (refs : K → List (Move 2))
    (base : ℕ) (mem : ℕ → ℕ)
    (hread : ∀ (k : K) (i : ℕ) (hi : i < (packetRow (refs k)).length),
      mem (base + ptr k + i) = (packetRow (refs k))[i]) :
    RepairRAM.PacketMemory ptr refs base mem := by
  refine ⟨?_, ?_⟩
  · intro k
    exact hread k 0 (Nat.zero_lt_succ _)
  · intro k i
    have hi : i.val + 1 < (packetRow (refs k)).length := Nat.succ_lt_succ i.isLt
    change mem (base + ptr k + 1 + i.val) = _
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact hread k (i.val + 1) hi

private noncomputable def templateData (alphabet : Fin letters → EvenWires) (a : ℕ) : ℕ :=
  let row := Function.extend OrbitLookup.Key.index (templateRow alphabet) (fun _ => []) (a / 145)
  row[a % 145]?.getD 0

private noncomputable def repairPointers : ℕ → ℕ :=
  Function.extend OrbitLookup.Key.index RepairRAM.offset (fun _ => 0)

private theorem repairPointers_at (k : OrbitLookup.Key) : repairPointers k.index = RepairRAM.offset k :=
  OrbitLookup.Key.index_injective.extend_apply _ _ k

private theorem templateData_at (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key)
    {i : ℕ} (hi : i < (templateRow alphabet k).length) :
    templateData alphabet (RepairRAM.offset k + i) = (templateRow alphabet k)[i] := by
  have hl : i < 145 := hi.trans_le (by
    simp only [templateRow, packetRow, List.length_cons, List.length_map]
    have h := RepairRAM.forKey_length_le alphabet k
    omega)
  have hd : (RepairRAM.offset k + i) / 145 = k.index := by
    rw [RepairRAM.offset, Nat.mul_comm 145, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt hl, zero_add]
  have hm : (RepairRAM.offset k + i) % 145 = i := by
    rw [RepairRAM.offset, Nat.mul_comm 145, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  simp only [templateData, hd, hm, OrbitLookup.Key.index_injective.extend_apply _ _ k,
    List.getElem?_eq_getElem hi, Option.getD_some]

private theorem templateData_fits (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key)
    {i : ℕ} (hi : i < (templateRow alphabet k).length) : RepairRAM.offset k + i < RepairRAM.templateWords := by
  unfold RepairRAM.offset RepairRAM.templateWords
  have hlen : i < 145 := hi.trans_le (by
    simp only [templateRow, packetRow, List.length_cons, List.length_map]
    exact Nat.succ_le_succ (RepairRAM.forKey_length_le alphabet k))
  exact (Nat.add_lt_add_left hlen _).trans_le ((Nat.mul_succ ..).ge.trans (Nat.mul_le_mul_left _ k.index_lt))

private noncomputable def selectorRows (l : Layout) (rank : EvenWires ≃ Fin letters)
    (k : Fin (SelectorInit.indices (blocks l)).length) : List ℕ :=
  (SelectorInit.fields l.unit l.raw l.routeTable l.origin rank ((SelectorInit.indices (blocks l)).get k)).map Prod.snd

private def gridRows (l : Layout) (hd : l.active ≤ l.side) (k : Fin (jobs l hd).length) : List ℕ :=
  (GridHeaders.fields l.grid ((jobs l hd).get k)).map Prod.snd

private noncomputable def repairRows (l : Layout) (k : Fin (packets l).length) : List ℕ :=
  (TablePacketStream.fields l.repairTable ((packets l).get k)).map Prod.snd

private noncomputable def sections (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters) :
    Fin 10 → Section :=
  let lc := DepthPass.layout (m := l.side) l.origin rank
  ![⟨l.routeTable, OrbitLookup.tableLength, OrbitLookup.table rank.symm⟩,
    ⟨l.repairPointers, OrbitLookup.tableLength, repairPointers⟩,
    ⟨l.repairTable, RepairRAM.templateWords, templateData rank.symm⟩,
    records l.selectorDesc SelectorInit.registers.length (selectorRows l rank),
    records l.gridDesc GridHeaders.registers.length (gridRows l hd),
    records l.repairDesc TablePacketStream.registers.length (repairRows l),
    records lc.header 3 (headerRows lc (blocks l)),
    ⟨lc.ranks, l.side, fun _ => letters⟩, ⟨lc.fixedRanks, letters, id⟩,
    ⟨cacheStart l.origin l.side, 61 * l.side * l.side * letters,
      cacheValues (u := l.unit) (W := l.width) (activeDepths l.side l.active) rank⟩]

private structure SectionSpace (l : Layout) (hd : l.active ≤ l.side) (floor : ℕ) : Prop where
  floor : floor ≤ l.routeTable
  routes : l.routeTable + OrbitLookup.tableLength ≤ l.repairPointers
  pointers : l.repairPointers + OrbitLookup.tableLength ≤ l.repairTable
  templates : l.repairTable + RepairRAM.templateWords ≤ l.selectorDesc
  selector : l.selectorDesc + (SelectorInit.indices (blocks l)).length * SelectorInit.registers.length ≤ l.gridDesc
  grid : l.gridDesc + (jobs l hd).length * GridHeaders.registers.length ≤ l.repairDesc
  repairs : l.repairDesc + (packets l).length * TablePacketStream.registers.length ≤ l.origin

private theorem allocated_sections {m d raw floor : ℕ} (hd : d ≤ m) :
    SectionSpace (allocate m d raw floor hd) hd floor := by
  obtain ⟨ht, hs, hg, hr⟩ := allocate_descriptor_space (raw := raw) (floor := floor) hd
  exact ⟨le_rfl, le_rfl, le_rfl, ht, hs, hg, hr⟩

private theorem sections_ordered (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    {floor : ℕ} (h : SectionSpace l hd floor) :
    (List.ofFn (sections l hd rank)).Pairwise (fun a b => a.finish ≤ b.base) := by
  let lc := DepthPass.layout (m := l.side) l.origin rank
  have h1 : lc.header + l.side * 3 ≤ lc.ranks := by
    change l.origin + l.side * 3 ≤ l.origin + 3 * l.side
    omega
  have h2 : lc.ranks + l.side ≤ lc.fixedRanks := by
    change l.origin + 3 * l.side + l.side ≤ l.origin + 4 * l.side
    omega
  have h3 : lc.fixedRanks + letters ≤ cacheStart l.origin l.side := le_rfl
  change [sections l hd rank 0, sections l hd rank 1, sections l hd rank 2, sections l hd rank 3,
    sections l hd rank 4, sections l hd rank 5, sections l hd rank 6, sections l hd rank 7,
    sections l hd rank 8, sections l hd rank 9].Pairwise (fun a b => a.finish ≤ b.base)
  exact ordered_cons _ _ _ h.routes (ordered_cons _ _ _ h.pointers (ordered_cons _ _ _ h.templates
    (ordered_cons _ _ _ h.selector (ordered_cons _ _ _ h.grid (ordered_cons _ _ _ h.repairs
      (ordered_cons _ _ _ h1 (ordered_cons _ _ _ h2 (ordered_cons _ _ _ h3
        (List.Pairwise.cons (by simp) List.Pairwise.nil)))))))))

private noncomputable def memoryFor (l : Layout) (hd : l.active ≤ l.side) (floor : ℕ)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) : ℕ → ℕ :=
  fun a => if a < floor then input a else image (List.ofFn (sections l hd rank)) a

noncomputable def initialMemory {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) : ℕ → ℕ :=
  memoryFor (allocate m d raw floor hd) hd floor rank input

theorem initialMemory_input {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) {a : ℕ} (ha : a < floor) :
    initialMemory (raw := raw) (floor := floor) hd rank input a = input a := ite_eq_left ha

theorem initialMemory_upper {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input output : ℕ → ℕ) {a : ℕ} (ha : floor ≤ a) :
    initialMemory (raw := raw) (floor := floor) hd rank input a =
      initialMemory (raw := raw) (floor := floor) hd rank output a := by
  unfold initialMemory memoryFor
  rw [ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr ha)]

private theorem sections_base_le (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    {floor : ℕ} (hs : SectionSpace l hd floor) (i : Fin 10) :
    floor ≤ (sections l hd rank i).base := by
  have h0 := hs.floor
  have h1 : floor ≤ l.repairPointers := (h0.trans (Nat.le_add_right ..)).trans hs.routes
  have h2 : floor ≤ l.repairTable := (h1.trans (Nat.le_add_right ..)).trans hs.pointers
  have h3 : floor ≤ l.selectorDesc := (h2.trans (Nat.le_add_right ..)).trans hs.templates
  have h4 : floor ≤ l.gridDesc := (h3.trans (Nat.le_add_right ..)).trans hs.selector
  have h5 : floor ≤ l.repairDesc := (h4.trans (Nat.le_add_right ..)).trans hs.grid
  have h6 : floor ≤ l.origin := (h5.trans (Nat.le_add_right ..)).trans hs.repairs
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h6.trans (Nat.le_add_right ..)
  · exact h6.trans (Nat.le_add_right ..)
  · exact (h6.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

private theorem section_read (l : Layout) (hd : l.active ≤ l.side) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) {floor : ℕ} (hs : SectionSpace l hd floor) (i : Fin 10) (a : ℕ)
    (ha : a < (sections l hd rank i).size) :
    memoryFor l hd floor rank input ((sections l hd rank i).base + a) = (sections l hd rank i).value a := by
  have hOrder := sections_ordered l hd rank hs
  have hFloor := sections_base_le l hd rank hs i
  unfold memoryFor
  rw [ite_eq_right (not_lt.mpr (hFloor.trans (Nat.le_add_right ..)))]
  exact image_at _ hOrder (sections l hd rank i) (List.mem_ofFn.mpr ⟨i, rfl⟩) a ha

private theorem memoryFor_chooser (l : Layout) (hd : l.active ≤ l.side)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) {floor : ℕ} (hs : SectionSpace l hd floor) (hu : 0 < l.unit) :
    ChooseRoutesRAM.GeometryMemory (DepthPass.layout l.origin rank) (blocks l) (memoryFor l hd floor rank input) := by
  let lc := DepthPass.layout (m := l.side) l.origin rank
  let mem := memoryFor l hd floor rank input
  let fetch := section_read l hd rank input hs
  have hHeader (j : Fin l.side) (i : Fin 3) :
      mem (lc.header + 3 * j.val + i.val) = (headerRows lc (blocks l) j)[i.val] := by
    obtain ⟨h, he⟩ := records_get (base := lc.header) (headerRows lc (blocks l)) j i.val rfl i.isLt
    rw [Nat.mul_comm, Nat.add_assoc]
    exact (fetch 6 _ h).trans he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have h := hHeader j 0
    change mem (lc.header + 3 * j.val + 0) = lc.terms j at h
    exact ⟨h, hHeader j 1, hHeader j 2⟩
  · intro k
    exact fetch 8 _ k.isLt
  · intro j
    exact fetch 7 _ j.isLt
  · intro q e he c
    rw [product_unset]
    exact (fetch 9 _ (cacheIndex_lt rank e c)).trans (cacheValues_at hu _ rank e he c)

private theorem memoryFor_templates (l : Layout) (hd : l.active ≤ l.side)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) {floor : ℕ} (hs : SectionSpace l hd floor) :
    RepairRAM.TemplateMemory rank.symm l.repairTable (memoryFor l hd floor rank input) := by
  let mem := memoryFor l hd floor rank input
  let fetch := section_read l hd rank input hs
  apply packet_memory_of_rows RepairRAM.offset (RepairTemplate.forKey rank.symm) l.repairTable mem
  intro k i hi
  rw [Nat.add_assoc]
  exact (fetch 2 _ (templateData_fits _ k hi)).trans (templateData_at _ k hi)

private theorem memoryFor_descriptors (l : Layout) (hd : l.active ≤ l.side)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) {floor : ℕ} (hs : SectionSpace l hd floor) :
    (∀ k : Fin (SelectorInit.indices (blocks l)).length,
      Block.HoldsList (l.selectorDesc + k.val * SelectorInit.registers.length)
        (selectorRows l rank k) (memoryFor l hd floor rank input)) ∧
    (∀ k : Fin (jobs l hd).length,
      Block.HoldsList (l.gridDesc + k.val * GridHeaders.registers.length)
        (gridRows l hd k) (memoryFor l hd floor rank input)) ∧
    (∀ k : Fin (packets l).length,
      Block.HoldsList (l.repairDesc + k.val * TablePacketStream.registers.length)
        (repairRows l k) (memoryFor l hd floor rank input)) := by
  let mem := memoryFor l hd floor rank input
  let fetch := section_read l hd rank input hs
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have hn : (selectorRows l rank k).length = SelectorInit.registers.length := by
      let i := ((SelectorInit.indices (blocks l)).get k)
      have h := congrArg List.length (SelectorInit.fields_registers l.unit l.raw l.routeTable l.origin rank i)
      simpa only [selectorRows, List.length_map] using h
    exact records_hold (s := SelectorInit.registers.length) (base := l.selectorDesc) (selectorRows l rank) k hn mem (fetch 3)
  · intro k
    have hn : (gridRows l hd k).length = GridHeaders.registers.length := by simp only [gridRows, GridHeaders.fields, List.length_map]
    exact records_hold (s := GridHeaders.registers.length) (base := l.gridDesc) (gridRows l hd) k hn mem (fetch 4)
  · intro k
    exact records_hold (s := TablePacketStream.registers.length) (base := l.repairDesc) (repairRows l) k rfl mem (fetch 5)

private theorem memoryFor_geometry (l : Layout) (hd : l.active ≤ l.side)
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) {floor : ℕ} (hs : SectionSpace l hd floor) (hu : 0 < l.unit) :
    Geometry l hd rank (memoryFor l hd floor rank input) := by
  obtain ⟨hs', hg, hr⟩ := memoryFor_descriptors l hd rank input hs
  let fetch := section_read l hd rank input hs
  exact ⟨memoryFor_chooser l hd rank input hs hu, fun i hi => fetch 0 i hi, hs', hg,
    fun k => (fetch 1 k.index k.index_lt).trans (repairPointers_at k),
    memoryFor_templates l hd rank input hs, hr⟩

theorem initial_geometry {m d raw floor : ℕ} (hd : d ≤ m) (hu : 0 < integerWidthUnit (m + 1))
    (rank : EvenWires ≃ Fin letters) (input : ℕ → ℕ) :
    Geometry (allocate m d raw floor hd) hd rank (initialMemory (raw := raw) (floor := floor) hd rank input) :=
  memoryFor_geometry _ hd rank input (allocated_sections hd) hu

/-- Passing the lower input to an earlier routine keeps the solver geometry,
which is stored wholly above it. -/
theorem geometry_frame {m d raw floor : ℕ} (hd : d ≤ m)
    (rank : EvenWires ≃ Fin letters) {mem memory : ℕ → ℕ}
    (hg : Geometry (allocate m d raw floor hd) hd rank mem)
    (hf : ∀ a, floor ≤ a → memory a = mem a) :
    Geometry (allocate m d raw floor hd) hd rank memory := by
  let l := allocate m d raw floor hd
  let lc := DepthPass.layout (m := m) l.origin rank
  have h := allocated_sections (raw := raw) (floor := floor) hd
  have hbase (i : Fin 10) : floor ≤ (sections l hd rank i).base := sections_base_le l hd rank h i
  have hholds (b : ℕ) (xs : List ℕ) (hb : floor ≤ b) (hs : Block.HoldsList b xs mem) :
      Block.HoldsList b xs memory := hs.frame fun a hlo _ => hf a (hb.trans hlo)
  have hchooser : ChooseRoutesRAM.GeometryMemory lc (blocks l) memory := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨h₀, h₁, h₂⟩ := hg.chooser.header j
      refine ⟨?_, ?_, ?_⟩
      · exact (hf _ ((hbase 6).trans (Nat.le_add_right ..))).trans h₀
      · exact (hf _ ((hbase 6).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans h₁
      · exact (hf _ ((hbase 6).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))).trans h₂
    · intro i
      exact (hf _ ((hbase 8).trans (Nat.le_add_right ..))).trans (hg.chooser.fixed i)
    · intro j
      exact (hf _ ((hbase 7).trans (Nat.le_add_right ..))).trans (hg.chooser.unsetRanks j)
    · intro q e he c
      exact (hf _ ((hbase 9).trans (Nat.le_add_right ..))).trans (hg.chooser.cache q e he c)
  refine ⟨hchooser, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hf _ ((hbase 0).trans (Nat.le_add_right ..))).trans (hg.routeTable i hi)
  · intro k
    exact hholds _ _ ((hbase 3).trans (Nat.le_add_right ..)) (hg.selectorHeaders k)
  · intro k
    exact hholds _ _ ((hbase 4).trans (Nat.le_add_right ..)) (hg.gridHeaders k)
  · intro k
    exact (hf _ ((hbase 1).trans (Nat.le_add_right ..))).trans (hg.pointers k)
  · refine ⟨?_, ?_⟩
    · intro k
      exact (hf _ ((hbase 2).trans (Nat.le_add_right ..))).trans (hg.templates.count k)
    · intro k
      exact hholds _ _ ((hbase 2).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
        (hg.templates.encoded k)
  · intro k
    exact hholds _ _ ((hbase 5).trans (Nat.le_add_right ..)) (hg.repairHeaders k)

/-- Dimension-independent data stored in the solver's three lookup tables. -/
structure FixedGeometry (l : Layout) (rank : EvenWires ≃ Fin letters) (mem : ℕ → ℕ) : Prop where
  routes : ∀ i < OrbitLookup.tableLength, mem (l.routeTable + i) = OrbitLookup.table rank.symm i
  pointers : ∀ k : OrbitLookup.Key, mem (l.repairPointers + k.index) = RepairRAM.offset k
  repairs : RepairRAM.TemplateMemory rank.symm l.repairTable mem

private noncomputable def fixedSections (l : Layout) (rank : EvenWires ≃ Fin letters) : List Section :=
  [⟨l.routeTable, OrbitLookup.tableLength, OrbitLookup.table rank.symm⟩,
    ⟨l.repairPointers, OrbitLookup.tableLength, repairPointers⟩,
    ⟨l.repairTable, RepairRAM.templateWords, templateData rank.symm⟩]

/-- The fixed input image has only the route table, repair pointers, and
repair packets above the raw input. -/
noncomputable def initialFixedMemory {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) : ℕ → ℕ :=
  let l := allocate m d raw floor hd
  fun a => if a < floor then input a else image (fixedSections l rank) a

theorem initialFixedMemory_input {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) {a : ℕ} (ha : a < floor) :
    initialFixedMemory (raw := raw) (floor := floor) hd rank input a = input a := ite_eq_left ha

theorem initialFixedGeometry {m d raw floor : ℕ} (hd : d ≤ m) (rank : EvenWires ≃ Fin letters)
    (input : ℕ → ℕ) :
    FixedGeometry (allocate m d raw floor hd) rank (initialFixedMemory (raw := raw) (floor := floor) hd rank input) := by
  let l := allocate m d raw floor hd
  let a : Section := ⟨l.routeTable, OrbitLookup.tableLength, OrbitLookup.table rank.symm⟩
  let b : Section := ⟨l.repairPointers, OrbitLookup.tableLength, repairPointers⟩
  let c : Section := ⟨l.repairTable, RepairRAM.templateWords, templateData rank.symm⟩
  let ss := [a, b, c]
  have hOrder : ss.Pairwise (fun x y => x.finish ≤ y.base) :=
    ordered_cons _ _ _ le_rfl (ordered_cons _ _ _ le_rfl (List.Pairwise.cons (by simp) List.Pairwise.nil))
  have ha : floor ≤ a.base := le_rfl
  have hb : floor ≤ b.base := Nat.le_add_right ..
  have hc : floor ≤ c.base := hb.trans (Nat.le_add_right ..)
  let mem := initialFixedMemory (raw := raw) (floor := floor) hd rank input
  have fetch (s : Section) (hs : s ∈ ss) (hlo : floor ≤ s.base) (j : ℕ) (hj : j < s.size) :
      mem (s.base + j) = s.value j := by
    change (if s.base + j < floor then input (s.base + j) else image ss (s.base + j)) = _
    rw [ite_eq_right (not_lt.mpr (hlo.trans (Nat.le_add_right ..)))]
    exact image_at ss hOrder s hs j hj
  refine ⟨fun i hi => fetch a (by simp [ss]) ha i hi, fun k =>
    (fetch b (by simp [ss]) hb k.index k.index_lt).trans (repairPointers_at k), ?_⟩
  apply packet_memory_of_rows RepairRAM.offset (RepairTemplate.forKey rank.symm) l.repairTable mem
  intro k i hi
  rw [Nat.add_assoc]
  exact (fetch c (by simp [ss]) hc _ (templateData_fits _ k hi)).trans (templateData_at _ k hi)

end Rubik.Cube.Slotnet61.CoreRAM
