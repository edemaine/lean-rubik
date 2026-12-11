module

public import Rubik.FlatFourChoiceStartup
import all Rubik.FlatFourChoiceStartup
import Mathlib.Tactic

/-! Identify the register assignments with the entry conditions of
the geometry writers and the even and odd solvers. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout.Startup

open Cslib.WordRAM RAMGeometryExpr RAMRegisterInit Geometry

attribute [local irreducible] fixedEnd routeTable BlockTable.blockSize

private theorem ofFn_cons {n : ℕ} {α : Type} (v : α) (vs : Fin n → α) :
    List.ofFn (Matrix.vecCons v vs) = v :: List.ofFn vs := by
  rw [List.ofFn_succ, Matrix.cons_val_zero]
  simp only [Matrix.cons_val_succ]

private theorem numbered_eval (m c : ℕ) {n : ℕ} (es : List E) (vs : Fin n → ℕ)
    (h : es.map (Expr.eval (inputs m c)) = List.ofFn vs) :
    evaluated m c (numbered es) = vector vs := by
  have hlen : es.length = n := by simpa only [List.length_map, List.length_ofFn] using congrArg List.length h
  subst n
  have hi (i : Fin es.length) : (es.get i).eval (inputs m c) = vs i := by
    have hget := List.getElem_of_eq h (i := i.val) (by simpa only [List.length_map] using i.isLt)
    rw [List.getElem_map, List.getElem_ofFn] at hget
    exact hget
  unfold numbered evaluated vector
  simp only [List.ofFn_eq_map, List.map_map, Function.comp_def, hi]

private theorem linear_eval_at (m u : ℕ) (v : Fin 6 → ℕ) (b : ℕ → ℕ)
    (hd : v 0 = m) (hu : v 1 = u) (haddr : ∀ i, (pbase i).eval v = b i)
    (s : LinearGeometryRAM.Kind) :
    (linearFields s).map (Expr.eval v) =
      List.ofFn (LinearGeometryRAM.args
        ⟨⟨b 0, b 10, b 11, b 26, b 26 + m, b 25, flagTable, b 13, b 24⟩,
          b 9, b 27, tagTable, b 30, b 31, planeTable⟩ m u s) := by
  have hc : (linearCount s).eval v = LinearGeometryRAM.count m u s := by
    cases s <;> simp [linearCount, LinearGeometryRAM.count, strips, broad, Expr.eval, BinOp.eval, hd, hu,
      Sparse.oddStripCount, wide]
  simp [linearFields, LinearGeometryRAM.args, Expr.eval, BinOp.eval, hc, haddr, hd, hu]

private theorem linear_pass_eval (m c : ℕ) (s : LinearGeometryRAM.Kind) :
    evaluated m c (passFields (.linear s)) = Geometry.fields m (unitFor m) (.linear s) := by
  have he : (linearFields s).map (Expr.eval (inputs m c)) =
      List.ofFn (LinearGeometryRAM.args (linear m) m (unitFor m) s) :=
    linear_eval_at m (unitFor m) (inputs m c) (base m) (arg_dim m c) (arg_unit m c) (eval_bases m c) s
  simp [passFields, Geometry.fields, evaluated, addresses, eval_bases]
  exact numbered_eval m c _ _ he

private theorem row_eval_at (m u n : ℕ) (e : E) (v : Fin 6 → ℕ) (b : ℕ → ℕ)
    (hd : v 0 = m) (hu : v 1 = u) (hn : e.eval v = n)
    (haddr : ∀ i, (pbase i).eval v = b i) :
    (rowFields e).map (Expr.eval v) =
      List.ofFn (RowGeometryRAM.args
        ⟨b 0, b 10, b 11, b 26, b 26 + m, b 25, flagTable, b 13, b 24⟩ m u n) := by
  simp [rowFields, RowGeometryRAM.args, Expr.eval, BinOp.eval, hd, hu, hn, haddr]

private theorem trials_pass_eval (m c : ℕ) :
    evaluated m c (passFields .trials) = Geometry.fields m (unitFor m) .trials := by
  have he : (rowFields (dim * 36)).map (Expr.eval (inputs m c)) =
      List.ofFn (RowGeometryRAM.args (rows m) m (unitFor m) (m * 36)) :=
    row_eval_at m (unitFor m) (m * 36) (dim * 36) (inputs m c) (base m) rfl rfl rfl (eval_bases m c)
  simp [passFields, Geometry.fields, evaluated, addresses, eval_bases]
  exact numbered_eval m c _ _ he

private theorem commits_pass_eval (m c : ℕ) :
    evaluated m c (passFields .commits) = Geometry.fields m (unitFor m) .commits := by
  have he : (rowFields (dim * 3)).map (Expr.eval (inputs m c)) =
      List.ofFn (RowGeometryRAM.args (rows m) m (unitFor m) (m * 3)) :=
    row_eval_at m (unitFor m) (m * 3) (dim * 3) (inputs m c) (base m) rfl rfl rfl (eval_bases m c)
  simp [passFields, Geometry.fields, evaluated, addresses, eval_bases]
  exact numbered_eval m c _ _ he

private theorem route_eval_at (m u R : ℕ) (v : Fin 6 → ℕ) (b : ℕ → ℕ)
    (hd : v 0 = m) (hu : v 1 = u) (hr : v 5 = R)
    (hc : nroutes.eval v = RoutePassRAM.count m u) (haddr : ∀ i, (pbase i).eval v = b i) :
    routeFields.map (Expr.eval v) =
      List.ofFn (RouteGeometryRAM.args
        ⟨b 27, b 28, b 29, b 30, identityTable, allowedTable, maskTable, R⟩ m u) := by
  have hw : broad.eval v = wide u := by simp [broad, Expr.eval, hu, wide]
  have hb : nblocks.eval v = BlockTable.blocks u := by
    simp [nblocks, broad, Expr.eval, BinOp.eval, hu, BlockTable.blocks, wide]
  simp [routeFields, RouteGeometryRAM.args, Expr.eval, hd, hr, hc, haddr, hw, hb]

private theorem route_pass_eval (m c : ℕ) :
    evaluated m c (passFields .route) = Geometry.fields m (unitFor m) .route := by
  have he : routeFields.map (Expr.eval (inputs m c)) =
      List.ofFn (RouteGeometryRAM.args (column m) m (unitFor m)) :=
    route_eval_at m (unitFor m) routeTable (inputs m c) (base m) rfl rfl rfl
      (eval_routes m c) (eval_bases m c)
  simp [passFields, Geometry.fields, evaluated, addresses, eval_bases]
  exact numbered_eval m c _ _ he

private theorem stage_eval_at (m u : ℕ) (v : Fin 6 → ℕ) (b : ℕ → ℕ)
    (hd : v 0 = m) (hu : v 1 = u) (hl : v 2 = m.log2 + 1)
    (haddr : ∀ i, (pbase i).eval v = b i) (p : Fin 3) :
    (stageFields p).map (Expr.eval v) =
      List.ofFn (StageGeometryRAM.args m (width u p) (b 31) (b 32) p) := by
  have hw : broad.eval v = wide u := by simp [broad, Expr.eval, hu, wide]
  have hn : narrow.eval v = dense u := by simp [narrow, Expr.eval, hu, dense]
  have hs (w : E) : (strips w).eval v = Sparse.oddStripCount m (w.eval v) := by
    simp [strips, Expr.eval, BinOp.eval, hd, Sparse.oddStripCount]
  by_cases hp : p = 0 <;> simp [stageFields, StageGeometryRAM.args, width, hp,
    Expr.eval, hd, hl, haddr, hw, hn, hs]

private theorem stage_pass_eval (m c : ℕ) (p : Fin 3) :
    evaluated m c (passFields (.stage p)) = Geometry.fields m (unitFor m) (.stage p) := by
  have he : (stageFields p).map (Expr.eval (inputs m c)) =
      List.ofFn (StageGeometryRAM.args m (width (unitFor m) p) (base m 31) (base m 32) p) :=
    stage_eval_at m (unitFor m) (inputs m c) (base m) rfl rfl rfl (eval_bases m c) p
  simp [passFields, Geometry.fields, evaluated, addresses, eval_bases]
  exact numbered_eval m c _ _ he

private theorem scan_eval_at (m : ℕ) (v : Fin 6 → ℕ) (b : ℕ → ℕ) (hd : v 0 = m)
    (haddr : ∀ i, (pbase i).eval v = b i) :
    scanFields.map (Expr.eval v) = List.ofFn (![m, b 24, b 7, b 2, b 3, b 6] : Fin 6 → ℕ) := by
  simp [scanFields, Expr.eval, hd, haddr]

private theorem scan_pass_eval (m c : ℕ) (s : ScanGeometry.Kind) :
    evaluated m c (passFields (.scan s)) = Geometry.fields m (unitFor m) (.scan s) := by
  have he : scanFields.map (Expr.eval (inputs m c)) = List.ofFn (ScanGeometry.args m) :=
    scan_eval_at m (inputs m c) (base m) rfl (eval_bases m c)
  simp [passFields, Geometry.fields, evaluated, addresses, eval_bases, Expr.eval]
  exact numbered_eval m c _ _ he

private theorem pass_eval (m c : ℕ) (k : Pass) :
    evaluated m c (passFields k) = Geometry.fields m (unitFor m) k := by
  cases k with
  | linear s => exact linear_pass_eval m c s
  | trials => exact trials_pass_eval m c
  | commits => exact commits_pass_eval m c
  | route => exact route_pass_eval m c
  | stage p => exact stage_pass_eval m c p
  | scan s => exact scan_pass_eval m c s

theorem geometry_loaded {m c : ℕ} {b : Bool} {x : Data CoreSize}
    (h : Loaded m c b x) : Geometry.Registers m (unitFor m) x := by
  intro k hk i v hv
  rw [← pass_eval m c k] at hv
  obtain ⟨⟨j, e⟩, hj, he⟩ := List.mem_map.mp hv
  have hj' : j = i.val := congrArg Prod.fst he
  have hv' : e.eval (inputs m c) = v := congrArg Prod.snd he
  have hmem : (geometryBank k j, e) ∈ fieldsAll b :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨k, hk, List.mem_map.mpr ⟨(j, e), hj, rfl⟩⟩))
  have hr := (h _ hmem).trans hv'
  have heq : geometryBank k j = RAMRegions.bank (slot k) i := by
    unfold geometryBank
    rw [hj']
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [heq, Data.comap_regs] using hr

theorem tail_loaded {m c : ℕ} {b : Bool} {x : Data CoreSize} (h : Loaded m c b x) :
    TailRegisters m x := by
  have htail (p : Task) (hp : p ∈ tailFields) :=
    h p (List.mem_append_left _ (List.mem_append_right _ hp))
  exact ⟨by simpa only [eval_bases] using htail (_, pbase 12) (List.mem_cons_self ..),
    by simpa only [Expr.eval, BinOp.eval, eval_bases] using htail (_, pbase 12 + 24) (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
    by simpa only [Expr.eval, BinOp.eval] using htail (_, 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))⟩

set_option linter.unusedSimpArgs false in
private theorem core_loaded {m c : ℕ} (x : Data CoreSize) (bank : Fin 159 → Fin CoreSize)
    (h : ∀ p ∈ coreFields bank, x.regs p.1 = p.2.eval (inputs m c)) :
    CoreRegisters m (unitFor m) (x.comap bank) := by
  constructor
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.prepBank PrepRAM.cursor), pbase 8) (List.get_mem (coreFields bank) ⟨0, by change 0 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.prepBank PrepRAM.stop), pbase 8 + strips broad * 7) (List.get_mem (coreFields bank) ⟨1, by change 1 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.prepBank PrepRAM.unit), 1) (List.get_mem (coreFields bank) ⟨2, by change 2 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.tagBank TagPassRAM.cursor), pbase 14) (List.get_mem (coreFields bank) ⟨3, by change 3 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.tagBank TagPassRAM.stop), pbase 14 + dim * 7) (List.get_mem (coreFields bank) ⟨4, by change 4 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.tagBank TagPassRAM.one), 1) (List.get_mem (coreFields bank) ⟨5, by change 5 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.routeBank RoutePassRAM.cursor), pbase 15) (List.get_mem (coreFields bank) ⟨6, by change 6 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.routeBank RoutePassRAM.stop), pbase 15 + nroutes * 34) (List.get_mem (coreFields bank) ⟨7, by change 7 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.routeBank RoutePassRAM.unit), 1) (List.get_mem (coreFields bank) ⟨8, by change 8 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.planesBank Rubik.Flat.Ternary.PlanesRAM.cursor), pbase 16) (List.get_mem (coreFields bank) ⟨9, by change 9 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.planesBank Rubik.Flat.Ternary.PlanesRAM.stop), pbase 16 + 6 * dim * 8) (List.get_mem (coreFields bank) ⟨10, by change 10 < 12; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (CoreRAM.planesBank Rubik.Flat.Ternary.PlanesRAM.one), 1) (List.get_mem (coreFields bank) ⟨11, by change 11 < 12; decide⟩)

set_option linter.unusedSimpArgs false in
private theorem move_loaded {m c : ℕ} (x : Data CoreSize) (bank : Fin 228 → Fin CoreSize)
    (h : ∀ p ∈ moveFields bank, x.regs p.1 = p.2.eval (inputs m c)) :
    MoveRegisters m (unitFor m) (x.comap bank) := by
  constructor
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.prepBank Rubik.Flat.Ternary.MoveScanPass.cursor), pbase 20) (List.get_mem (moveFields bank) ⟨0, by change 0 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.prepBank Rubik.Flat.Ternary.MoveScanPass.stop), pbase 20 + 108 * 8) (List.get_mem (moveFields bank) ⟨1, by change 1 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.prepBank Rubik.Flat.Ternary.MoveScanPass.unit), 1) (List.get_mem (moveFields bank) ⟨2, by change 2 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.firstBank StageRAM.descriptor), pbase 17) (List.get_mem (moveFields bank) ⟨3, by change 3 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.firstBank StageRAM.descriptorEnd), pbase 17 + strips broad * 17) (List.get_mem (moveFields bank) ⟨4, by change 4 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.firstBank StageRAM.one), 1) (List.get_mem (moveFields bank) ⟨5, by change 5 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.lowBank StageRAM.descriptor), pbase 18) (List.get_mem (moveFields bank) ⟨6, by change 6 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.lowBank StageRAM.descriptorEnd), pbase 18 + strips narrow * 17) (List.get_mem (moveFields bank) ⟨7, by change 7 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.lowBank StageRAM.one), 1) (List.get_mem (moveFields bank) ⟨8, by change 8 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.midBank Rubik.Flat.Ternary.MoveScanPass.cursor), pbase 21) (List.get_mem (moveFields bank) ⟨9, by change 9 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.midBank Rubik.Flat.Ternary.MoveScanPass.stop), pbase 21 + 8) (List.get_mem (moveFields bank) ⟨10, by change 10 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.midBank Rubik.Flat.Ternary.MoveScanPass.unit), 1) (List.get_mem (moveFields bank) ⟨11, by change 11 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.highBank StageRAM.descriptor), pbase 19) (List.get_mem (moveFields bank) ⟨12, by change 12 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.highBank StageRAM.descriptorEnd), pbase 19 + strips narrow * 17) (List.get_mem (moveFields bank) ⟨13, by change 13 < 15; decide⟩)
  · simpa only [Data.comap_regs, Expr.eval, BinOp.eval, eval_bases, eval_strips, eval_widths, eval_routes, MovePlan.preparation_length, arg_dim] using
      h (bank (EmitRAM.highBank StageRAM.one), 1) (List.get_mem (moveFields bank) ⟨14, by change 14 < 15; decide⟩)

theorem even_loaded {m c : ℕ} {x : Data CoreSize} (h : Loaded m c false x) :
    CoreRegisters m (unitFor m) ((x.comap evenBank).comap EvenRAM.coreBank) ∧
    MoveRegisters m (unitFor m) ((x.comap evenBank).comap EvenRAM.emitBank) ∧
    ((x.comap evenBank).comap EvenRAM.emitBank).regs EmitRAM.dest = base m 33 := by
  have he (p : Task) (hp : p ∈ evenFields) :=
    h p (List.mem_append_right _ hp)
  refine ⟨core_loaded x _ (fun p hp => he p (List.mem_append_left _ (List.mem_append_left _ hp))),
    move_loaded x _ (fun p hp => he p (List.mem_append_left _ (List.mem_append_right _ hp))), ?_⟩
  simpa only [Data.comap_regs, eval_bases] using
    he (evenBank (EvenRAM.emitBank EmitRAM.dest), pbase 33)
      (List.mem_append_right _ (List.mem_cons_self ..))

set_option maxRecDepth 512 in
set_option linter.unusedSimpArgs false in
theorem odd_loaded {m : ℕ} (q : Odd.State m) {x : Data CoreSize} (h : Loaded m (q none none).toNat true x) :
    CoreRegisters m (unitFor m) ((x.comap oddBank).comap Odd.FourChoiceRAM.SolverRAM.coreBank) ∧
    MoveRegisters m (unitFor m) ((x.comap oddBank).comap Odd.FourChoiceRAM.SolverRAM.emitBank) ∧
    OddRegisters q (x.comap oddBank) := by
  have ho (p : Task) (hp : p ∈ oddFields) :=
    h p (List.mem_append_right _ hp)
  have ha (p : Task) (hp : p ∈ adjustFields) :=
    ho p (List.mem_append_left _ (List.mem_append_right _ hp))
  have hp (p : Task) (hm : p ∈ crossFields) :=
    ho p (List.mem_append_right _ hm)
  refine ⟨core_loaded x _ (fun p hp => ho p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp)))),
    move_loaded x _ (fun p hp => ho p (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hp)))),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · constructor
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.cells, dim * dim) (List.get_mem (adjustFields) ⟨1, by change 1 < 14; decide⟩)
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.columns, dim) (List.get_mem (adjustFields) ⟨2, by change 2 < 14; decide⟩)
    · change x.regs (adjustBank Odd.FourChoiceRAM.AdjustRAM.colors) = base m 1
      simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.colors, pbase 1) (List.get_mem (adjustFields) ⟨3, by change 3 < 14; decide⟩)
    · change x.regs (adjustBank Odd.FourChoiceRAM.AdjustRAM.rowFlags) = base m 4
      simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.rowFlags, pbase 4) (List.get_mem (adjustFields) ⟨4, by change 4 < 14; decide⟩)
    · change x.regs (adjustBank Odd.FourChoiceRAM.AdjustRAM.colFlags) = base m 5
      simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.colFlags, pbase 5) (List.get_mem (adjustFields) ⟨5, by change 5 < 14; decide⟩)
    · change x.regs (adjustBank Odd.FourChoiceRAM.AdjustRAM.parities) = base m 7
      simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.parities, pbase 7) (List.get_mem (adjustFields) ⟨6, by change 6 < 14; decide⟩)
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.pivot, pivot) (List.get_mem (adjustFields) ⟨7, by change 7 < 14; decide⟩)
    · change x.regs (adjustBank Odd.FourChoiceRAM.AdjustRAM.table) = routeTable + 1024
      simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.table, Expr.var 5 + 1024) (List.get_mem (adjustFields) ⟨8, by change 8 < 14; decide⟩)
    · change x.regs (adjustBank Odd.FourChoiceRAM.AdjustRAM.dest) = base m 0
      simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.dest, pbase 0) (List.get_mem (adjustFields) ⟨9, by change 9 < 14; decide⟩)
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.one, 1) (List.get_mem (adjustFields) ⟨10, by change 10 < 14; decide⟩)
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.two, 2) (List.get_mem (adjustFields) ⟨11, by change 11 < 14; decide⟩)
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.four, 4) (List.get_mem (adjustFields) ⟨12, by change 12 < 14; decide⟩)
    · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
        ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.sixteen, 16) (List.get_mem (adjustFields) ⟨13, by change 13 < 14; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, Function.comp_apply, Expr.eval] using
      ha (adjustBank Odd.FourChoiceRAM.AdjustRAM.index, 0) (List.get_mem (adjustFields) ⟨0, by change 0 < 14; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.flag, pivot) (List.get_mem (crossFields) ⟨0, by change 0 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.zero, 0) (List.get_mem (crossFields) ⟨1, by change 1 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.one, 1) (List.get_mem (crossFields) ⟨2, by change 2 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.outRegister, pbase 33) (List.get_mem (crossFields) ⟨3, by change 3 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.base0, pbase 22) (List.get_mem (crossFields) ⟨4, by change 4 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.limit0, pbase 22 + 56) (List.get_mem (crossFields) ⟨5, by change 5 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.base1, pbase 23) (List.get_mem (crossFields) ⟨6, by change 6 < 8; decide⟩)
  · simpa only [Data.comap_regs, adjustBank, crossBank, Function.comp_apply, Expr.eval, BinOp.eval, eval_bases, arg_dim, arg_pivot, arg_route] using
      hp (crossBank Odd.FourChoiceRAM.PrefixRAM.limit1, pbase 23 + 56) (List.get_mem (crossFields) ⟨7, by change 7 < 8; decide⟩)

end Rubik.Flat.FourChoice.RAMLayout.Startup
