module

public import Rubik.FlatFourChoiceRAMReady
import Mathlib.Tactic

/-! Assemble concrete input conditions for the route planner from the raw
orbit encoding and the geometry and score records. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM BlockTable
attribute [local irreducible] blockSize fixedEnd routeTable

structure CoreRegisters (m u : ℕ) (x : Data 159) : Prop where
  pc : (x.comap CoreRAM.prepBank).regs PrepRAM.cursor = base m 8
  ps : (x.comap CoreRAM.prepBank).regs PrepRAM.stop = base m 8 + Sparse.oddStripCount m (wide u) * 7
  p1 : (x.comap CoreRAM.prepBank).regs PrepRAM.unit = 1
  tc : (x.comap CoreRAM.tagBank).regs TagPassRAM.cursor = base m 14
  ts : (x.comap CoreRAM.tagBank).regs TagPassRAM.stop = base m 14 + m * 7
  t1 : (x.comap CoreRAM.tagBank).regs TagPassRAM.one = 1
  rc : (x.comap CoreRAM.routeBank).regs RoutePassRAM.cursor = base m 15
  rs : (x.comap CoreRAM.routeBank).regs RoutePassRAM.stop = base m 15 + RoutePassRAM.count m u * 34
  r1 : (x.comap CoreRAM.routeBank).regs RoutePassRAM.unit = 1
  bc : (x.comap CoreRAM.planesBank).regs Rubik.Flat.Ternary.PlanesRAM.cursor = base m 16
  bs : (x.comap CoreRAM.planesBank).regs Rubik.Flat.Ternary.PlanesRAM.stop = base m 16 + 6 * m * 8
  b1 : (x.comap CoreRAM.planesBank).regs Rubik.Flat.Ternary.PlanesRAM.one = 1

private theorem fixed_below (m : ℕ) : fixedEnd ≤ base m 24 := Nat.le_add_right ..

theorem dimension_fit {m s : ℕ} (hm : 0 < m) (hs : s ≤ 40) :
    Fits (wordWidth m) (base m s) := addr_fits hm ((base_mono m hs).trans (Nat.le_add_right ..))

private theorem tag_addr_lt (m : ℕ) (p r : Bool) (a : Fin 12) {k : ℕ} (hk : k < 16) :
    tagAddr p r a k < base m 24 := by
  have hf := fixed_below m
  have hfinish : tagTable + 768 ≤ fixedEnd := by
    unfold fixedEnd tagTable
    omega
  have ha := a.isLt
  unfold tagAddr
  cases p <;> cases r <;> simp <;> omega

theorem quadratic_span (m : ℕ) (k : ℕ) (hk : k ≤ 1024) : k * (m * m) ≤ pitch m := by
  simpa only [pow_two] using square_span m k hk

private theorem tag_ready {m u : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 159) (y : Data 16)
    (r : CoreRegisters m u x) (hm : 0 < m) (hf : FixedTables x.mem) (hraw : EvenColors q x.mem)
    (h : Headers m u x.mem) (hreg : y.regs = (x.comap CoreRAM.tagBank).regs)
    (hmem : ∀ a < base m 24, y.mem a = x.mem a)
    (hp : CoreRAM.Picks (u := u) q (base m 24) y.mem) :
    TagPassRAM.Input (u := u) q (wordWidth m) (base m 14) (base m 0) (base m 24)
      (base m 27) tagTable y := by
  have hspan : m * 7 ≤ pitch m := by simpa only [Nat.mul_comm] using line_span m 7 (by decide)
  have hbound := span_le (m := m) (s := 14) (t := 24) (by decide) hspan
  have hrawEnd := span_le (m := m) (s := 0) (t := 24) (by decide)
    (by simpa only [Nat.one_mul] using quadratic_span m 1 (by decide))
  have hpicks : base m 24 + m ≤ base m 27 := span_le (by decide)
    (by simpa only [Nat.one_mul] using line_span m 1 (by decide))
  have htag : tagTable + 768 ≤ base m 27 := by
    have hf : fixedEnd ≤ base m 27 := Nat.le_add_right ..
    unfold fixedEnd at hf
    unfold tagTable
    omega
  refine ⟨hbound.trans (base_mono m (by decide)), hrawEnd.trans (base_mono m (by decide)), hpicks, htag,
    addr_fits hm (within (s := 27) (by decide) (by simpa using quadratic_span m 1 (by decide))),
    (congrFun hreg _).trans r.tc, (congrFun hreg _).trans r.ts, (congrFun hreg _).trans r.t1,
    ?_, ?_, hp, ?_⟩
  · intro i
    apply (h.tags i).frame
    intro a _ ha
    have hi := i.isLt
    change a < base m 14 + i.val * 7 + 7 at ha
    exact hmem a (by omega)
  · intro i j
    have hmul := Nat.mul_le_mul_right m (show i.val + 1 ≤ m from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hj := j.isLt
    exact (hmem _ (by omega)).trans (hraw i j)
  · intro p r i k hk
    exact (hmem _ (tag_addr_lt m p r i hk)).trans (hf.tag p r i k hk)


theorem route_count_le {m u : ℕ} (hw : wide u ≤ m) (hu : 64 ≤ u) :
    RoutePassRAM.count m u ≤ 6 * (m * m) := by
  have hB : 1 ≤ blockSize := by unfold blockSize; decide
  have hb := padded_width_le hu
  let n := Sparse.oddStripCount m (wide u)
  have hs : n * wide u ≤ 3 * m := strip_count_mul_width_le hw
  calc
    _ ≤ RoutePassRAM.count m u * blockSize := Nat.le_mul_of_pos_right _ hB
    _ = m * (n * (blocks u * blockSize)) := by unfold RoutePassRAM.count n; ring
    _ ≤ m * (n * (2 * wide u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
    _ = (2 * m) * (n * wide u) := by ring
    _ ≤ (2 * m) * (3 * m) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

private theorem table_addresses (m : ℕ) :
    identityTable + 64 ≤ base m 24 ∧ allowedTable + 65 ≤ base m 24 ∧
      maskTable + 65536 ^ blockSize ≤ base m 24 ∧ routeTable + 1024 ≤ base m 24 := by
  have hf := fixed_below m
  have he : fixedEnd = routeTable + 4096 := by unfold fixedEnd; rfl
  have hr : maskTable + 65536 ^ blockSize = routeTable := by unfold routeTable; rfl
  have hb : 4096 ≤ routeTable := by unfold routeTable maskTable; exact Nat.le_add_right ..
  unfold identityTable allowedTable
  omega

private theorem route_ready {m u : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 159) (y : Data 54)
    (r : CoreRegisters m u x) (hm : 0 < m) (hw : wide u ≤ m) (hu : 64 ≤ u)
    (hf : FixedTables x.mem) (h : Headers m u x.mem)
    (hreg : y.regs = (x.comap CoreRAM.routeBank).regs)
    (hmem : ∀ a < base m 24, y.mem a = x.mem a) (ht : CoreRAM.Tagged (u := u) q (base m 27) y.mem) :
    RoutePassRAM.Input (u := u) (Deterministic.prepared q u) (wordWidth m) (base m 15) (base m 27)
      (base m 28) (base m 30) (RouteGeometryRAM.routeLayout (column m)) y := by
  have hc := route_count_le hw hu
  have hspan : RoutePassRAM.count m u * 34 ≤ pitch m := by
    have h := quadratic_span m 204 (by decide)
    omega
  have hdesc := span_le (s := 15) (t := 24) (by decide) hspan
  have hboard : base m 27 + m * m ≤ base m 28 := span_le (by decide)
    (by simpa using quadratic_span m 1 (by decide))
  have hb : blockSize ≤ pitch m := by unfold pitch; omega
  have hsrc := span_le (m := m) (s := 28) (t := 29) (by decide) hb
  have hdg := span_le (m := m) (s := 29) (t := 30) (by decide) hb
  obtain ⟨hid, ha, hmask, hroute⟩ := table_addresses m
  have hTS : base m 24 ≤ base m 28 := base_mono m (by decide)
  refine ⟨hdesc.trans hTS, addr_fits hm (within (s := 15) (by decide) hspan), hboard,
    base_mono m (by decide), ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => le_rfl, fun _ => hdg, fun _ => hid.trans hTS, fun _ => ha.trans hTS,
    fun _ => hroute.trans hTS, fun _ => hmask.trans hTS, ?_, ht,
    (congrFun hreg _).trans r.rc, (congrFun hreg _).trans r.rs, (congrFun hreg _).trans r.r1⟩
  · intro a
    let l := RouteGeometryRAM.routeLayout (column m) a
    let start := GatherRouteRAM.startRow u a.1.val a.2.2
    let len := GatherRouteRAM.height m u a.1.val a.2.2
    have hlen : len ≤ blockSize := GatherRouteRAM.height_le ..
    have hlt : len ≤ m := (min_le_right ..).trans ((min_le_left ..).trans (Nat.sub_le ..))
    have hout : RoutePassRAM.outputSlot (base m 30) a + len ≤ limit m := by
      have ht := Nat.mul_le_mul_right (wide u) a.1.isLt.le
      have ht' := strip_count_mul_width_le hw
      have hbb := Nat.mul_le_mul_right blockSize a.2.2.isLt.le
      have hb' := padded_width_le hu
      have hstart : start ≤ 5 * m := by unfold start GatherRouteRAM.startRow; omega
      have hj := Nat.mul_le_mul_right m a.2.1.isLt.le
      have hh := poly_span m (m * m + 6 * m) (by nlinarith)
      have hs := within (m := m) (s := 30) (by decide) hh
      unfold RoutePassRAM.outputSlot
      change base m 30 + a.2.1.val * m + start + len ≤ _
      omega
    have haddress (i : ℕ) (hi : i < len) :
        ∃ j : Fin m, StridedLookupRAM.sourceAt (GatherRouteRAM.gather l) i =
          RoutePassRAM.taggedSlot (base m 27) j a.2.1 := by
      let p : Fin blockSize := ⟨i, hi.trans_le hlen⟩
      have hk : p.val < GatherRouteRAM.height m u a.1.val a.2.2 := hi
      let j := GatherRouteRAM.actualRow a.2.2 p hk
      refine ⟨j, ?_⟩
      change base m 27 + start * m + a.2.1.val + i * m = base m 27 + (start + i) * m + a.2.1.val
      ring
    have hd : base m 28 + blockSize ≤ base m 29 := hsrc
    have ho : base m 30 ≤ l.router.output := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    refine ⟨hlen, ?_, hid.trans hTS, hd, hdg.trans ho, ha.trans hTS, hmask.trans hTS,
      hroute.trans hTS, addr_fits hm hout, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj⟩ := haddress i hi
      rw [hj]
      have hj' := j.isLt
      have ha' := a.2.1.isLt
      have hb := Nat.mul_le_mul_right m (show j.val + 1 ≤ m from hj')
      rw [Nat.add_mul, Nat.one_mul] at hb
      unfold RoutePassRAM.taggedSlot
      change _ < base m 28
      omega
    · intro i hi
      obtain ⟨j, hj⟩ := haddress i hi
      rw [hj, ht j a.2.1]
      exact RouteLabelsRAM.taggedOrbit_lt _ _ _
    · intro i hi
      exact (hmem _ ((Nat.add_lt_add_left hi _).trans_le hid)).trans (hf.identity i hi)
    · intro i hi
      exact (hmem _ ((Nat.add_lt_add_left hi _).trans_le ha)).trans (hf.allowed i hi)
    · intro i hi
      exact (hmem _ ((Nat.add_lt_add_left hi _).trans_le hmask)).trans (hf.mask i hi)
    · intro i hi
      exact (hmem _ ((Nat.add_lt_add_left hi _).trans_le hroute)).trans (hf.route i hi)
  · intro i
    apply (h.routes i).frame
    intro a _ ha
    have hi := i.isLt
    change a < base m 15 + i.val * 34 + 34 at ha
    exact hmem a (by omega)


private theorem planes_ready {m u : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 159) (y : Data 15)
    (r : CoreRegisters m u x) (hm : 0 < m) (hu : 0 < u)
    (hf : FixedTables x.mem) (h : Headers m u x.mem)
    (hreg : y.regs = (x.comap CoreRAM.planesBank).regs)
    (hmem : ∀ a < base m 24, y.mem a = x.mem a) (hp : CoreRAM.Packed q hu (base m 30) y.mem) :
    Rubik.Flat.Ternary.PlanesRAM.InputWith m (wordWidth m) (base m 16) (base m 30) (base m 31) planeTable StageRAM.planeEntry y := by
  have hcount : 6 * m * 8 ≤ pitch m := by
    rw [show 6 * m * 8 = 48 * m by ring]
    exact line_span m 48 (by decide)
  have hdesc := span_le (s := 16) (t := 24) (by decide) hcount
  have htab : planeTable + 96 ≤ base m 24 := by
    have hb := fixed_below m
    have he : fixedEnd = routeTable + 4096 := by unfold fixedEnd; rfl
    unfold planeTable
    omega
  have hfit : Fits (wordWidth m) (base m 31 + 8 * m * m) := addr_fits hm
    (within (s := 31) (by decide) (by simpa only [Nat.mul_assoc] using quadratic_span m 8 (by decide)))
  refine ⟨hm, hdesc.trans (base_mono m (by decide)),
    span_le (s := 30) (t := 31) (by decide) (by simpa using quadratic_span m 1 (by decide)),
    htab.trans (base_mono m (by decide)), hfit, fun i j => (hp i j).1, ?_, ?_,
    (congrFun hreg _).trans r.bc, (congrFun hreg _).trans r.bs, (congrFun hreg _).trans r.b1⟩
  · intro p a ha
    have hq := (Rubik.Flat.Ternary.PlanesRAM.fieldID p).isLt
    exact (hmem _ (by omega)).trans (hf.plane p a ha)
  · intro i
    apply (h.planes i).frame
    intro p _ hp
    have hi := i.isLt
    change p < base m 16 + i.val * 8 + 8 at hp
    exact hmem p (by omega)

theorem core_ready {m u : ℕ} (q : Board (Fin m) (Fin m)) (x : Data 159)
    (r : CoreRegisters m u x) (hu : 0 < u) (hu64 : 64 ≤ u) (hw : wide u ≤ m)
    (hlog : wide u ≤ 2 * m.log2)
    (hf : FixedTables x.mem) (hraw : EvenColors q x.mem) (h : Headers m u x.mem)
    (ht : TailCells m u x.mem) :
    CoreRAM.Input (routes m u) (wordWidth m) q hu x := by
  have hm : 0 < m := (EmitRAM.wide_pos hu).trans_le hw
  have hspan : m ≤ pitch m := by simpa using line_span m 1 (by decide)
  exact ⟨prep_ready q _ hu hw hlog hf hraw h ht r.pc r.ps r.p1,
    span_le (s := 24) (t := 27) (by decide) hspan, span_le (s := 24) (t := 28) (by decide) hspan,
    span_le (s := 24) (t := 31) (by decide) hspan,
    fun y hreg hmem hp => tag_ready q x y r hm hf hraw h hreg hmem hp,
    fun y hreg hmem hp => route_ready q x y r hm hw hu64 hf h hreg hmem hp,
    fun y hreg hmem hp => planes_ready q x y r hm hu hf h hreg hmem hp⟩

end Rubik.Flat.FourChoice.RAMLayout
