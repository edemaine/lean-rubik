module

public import Rubik.FlatFourChoiceQuadraticRAM
public import Rubik.RAMRegisterInit
import Rubik.Slotnet61WidthRAM
import Mathlib.Tactic

/-! The arithmetic register initialization depends on the dimension,
strip width, and odd pivot bit. The program has a fixed register file
and evaluates a fixed list of expressions. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout.Startup

open Cslib.WordRAM RAMGeometryExpr RAMRegisterInit Geometry

attribute [local irreducible] fixedEnd routeTable

abbrev E := Expr 6
abbrev Task := Assignment 6 CoreSize

def inputs (m pivot : ℕ) : Fin 6 → ℕ := ![m, unitFor m, m.log2 + 1, pivot, fixedEnd, routeTable]

abbrev dim : E := .var 0
abbrev unit : E := .var 1
abbrev log : E := .var 2
abbrev pivot : E := .var 3

def narrow : E := 100000 * unit
def broad : E := 159871 * unit
def strips (w : E) : E := 2 * ((dim / w + 1) / 2) + 1

def pbase (s : ℕ) : E :=
  Expr.var 4 + .constant s * (1024 * ((dim + 1) * (dim + 1)) + .constant (3 * BlockTable.blockSize))

def nblocks : E := (broad + .constant (BlockTable.blockSize - 1)) / .constant BlockTable.blockSize
def nroutes : E := strips broad * dim * nblocks

private theorem eval_bases (m c s : ℕ) :
    (pbase s).eval (inputs m c) = base m s := by
  simp [pbase, Expr.eval, inputs, base, pitch, pow_two]

private theorem eval_widths (m c : ℕ) :
    broad.eval (inputs m c) = wide (unitFor m) ∧ narrow.eval (inputs m c) = dense (unitFor m) := by
  constructor <;> rfl

private theorem eval_strips (m c : ℕ) (w : E) :
    (strips w).eval (inputs m c) = Sparse.oddStripCount m (w.eval (inputs m c)) := rfl

private theorem eval_routes (m c : ℕ) :
    nroutes.eval (inputs m c) = RoutePassRAM.count m (unitFor m) := by
  change (strips broad).eval (inputs m c) * m * nblocks.eval (inputs m c) = _
  rw [eval_strips, (eval_widths m c).1]
  change Sparse.oddStripCount m (wide (unitFor m)) * m * BlockTable.blocks (unitFor m) = _
  unfold RoutePassRAM.count
  ring

private theorem arg_dim (m c : ℕ) : inputs m c 0 = m := rfl
private theorem arg_unit (m c : ℕ) : inputs m c 1 = unitFor m := rfl
private theorem arg_log (m c : ℕ) : inputs m c 2 = m.log2 + 1 := rfl
private theorem arg_pivot (m c : ℕ) : inputs m c 3 = c := rfl
private theorem arg_fixed (m c : ℕ) : inputs m c 4 = fixedEnd := rfl
private theorem arg_route (m c : ℕ) : inputs m c 5 = routeTable := rfl

def numbered (xs : List E) : List (ℕ × E) :=
  List.ofFn fun i : Fin xs.length => (i.val, xs.get i)

def evaluated (m c : ℕ) (xs : List (ℕ × E)) : List (ℕ × ℕ) :=
  xs.map fun (i, e) => (i, e.eval (inputs m c))

def linearCount (s : LinearGeometryRAM.Kind) : E :=
  match s with
  | .strips => strips broad
  | .planes => 6 * dim
  | .tails => 3
  | _ => dim

def linearFields (s : LinearGeometryRAM.Kind) : List E :=
  [0, linearCount s, 1, dim, unit, pbase 0, pbase 10, pbase 11, pbase 26, pbase 26 + dim,
    pbase 25, pbase 24, pbase 9, pbase 27, .constant tagTable, pbase 30, pbase 31,
    .constant planeTable, pbase 13]

def rowFields (n : E) : List E :=
  [0, n, 1, dim, unit, pbase 0, pbase 10, pbase 11, pbase 26, pbase 26 + dim,
    pbase 25, .constant flagTable, pbase 13, pbase 24]

def routeFields : List E :=
  [0, nroutes, 1, dim, broad, nblocks, pbase 27, pbase 28, pbase 29, pbase 30,
    .constant identityTable, .constant allowedTable, .constant maskTable, Expr.var 5]

def stageFields (p : Fin 3) : List E :=
  let w := if p = 0 then broad else narrow
  [0, strips w, 1, dim, w, pbase 31, pbase 32, .constant p.val, log]

def scanFields : List E := [dim, pbase 24, pbase 7, pbase 2, pbase 3, pbase 6]

def passFields (k : Pass) : List (ℕ × E) :=
  match k with
  | .linear s => numbered (linearFields s) ++ [(83, pbase (linSlot s))]
  | .trials => numbered (rowFields (dim * 36)) ++ [(270, pbase 10)]
  | .commits => numbered (rowFields (dim * 3)) ++ [(270, pbase 11)]
  | .route => numbered routeFields ++ [(142, pbase 15)]
  | .stage p => numbered (stageFields p) ++ [(73, pbase (17 + p.val))]
  | .scan s => numbered scanFields ++ [(9, 1), (10, pbase (ScanGeometry.slot s))]


def geometryBank (k : Pass) (i : ℕ) : Fin CoreSize :=
  RAMRegions.bank (slot k) (Fin.ofNat _ i)

def geometryFields (k : Pass) : List Task :=
  (passFields k).map fun (i, e) => (geometryBank k i, e)

def tailFields : List Task :=
  [(tailBank TailTablesRAM.cursor, pbase 12), (tailBank TailTablesRAM.stop, pbase 12 + 24),
   (tailBank TailTablesRAM.unit, 1)]

def coreFields (bank : Fin 159 → Fin CoreSize) : List Task :=
  [(bank (CoreRAM.prepBank PrepRAM.cursor), pbase 8),
   (bank (CoreRAM.prepBank PrepRAM.stop), pbase 8 + strips broad * 7),
   (bank (CoreRAM.prepBank PrepRAM.unit), 1),
   (bank (CoreRAM.tagBank TagPassRAM.cursor), pbase 14),
   (bank (CoreRAM.tagBank TagPassRAM.stop), pbase 14 + dim * 7),
   (bank (CoreRAM.tagBank TagPassRAM.one), 1),
   (bank (CoreRAM.routeBank RoutePassRAM.cursor), pbase 15),
   (bank (CoreRAM.routeBank RoutePassRAM.stop), pbase 15 + nroutes * 34),
   (bank (CoreRAM.routeBank RoutePassRAM.unit), 1),
   (bank (CoreRAM.planesBank Rubik.Flat.Ternary.PlanesRAM.cursor), pbase 16),
   (bank (CoreRAM.planesBank Rubik.Flat.Ternary.PlanesRAM.stop), pbase 16 + 6 * dim * 8),
   (bank (CoreRAM.planesBank Rubik.Flat.Ternary.PlanesRAM.one), 1)]

def moveFields (bank : Fin 228 → Fin CoreSize) : List Task :=
  [(bank (EmitRAM.prepBank Rubik.Flat.Ternary.MoveScanPass.cursor), pbase 20),
   (bank (EmitRAM.prepBank Rubik.Flat.Ternary.MoveScanPass.stop), pbase 20 + 108 * 8),
   (bank (EmitRAM.prepBank Rubik.Flat.Ternary.MoveScanPass.unit), 1),
   (bank (EmitRAM.firstBank StageRAM.descriptor), pbase 17),
   (bank (EmitRAM.firstBank StageRAM.descriptorEnd), pbase 17 + strips broad * 17),
   (bank (EmitRAM.firstBank StageRAM.one), 1),
   (bank (EmitRAM.lowBank StageRAM.descriptor), pbase 18),
   (bank (EmitRAM.lowBank StageRAM.descriptorEnd), pbase 18 + strips narrow * 17),
   (bank (EmitRAM.lowBank StageRAM.one), 1),
   (bank (EmitRAM.midBank Rubik.Flat.Ternary.MoveScanPass.cursor), pbase 21),
   (bank (EmitRAM.midBank Rubik.Flat.Ternary.MoveScanPass.stop), pbase 21 + 8),
   (bank (EmitRAM.midBank Rubik.Flat.Ternary.MoveScanPass.unit), 1),
   (bank (EmitRAM.highBank StageRAM.descriptor), pbase 19),
   (bank (EmitRAM.highBank StageRAM.descriptorEnd), pbase 19 + strips narrow * 17),
   (bank (EmitRAM.highBank StageRAM.one), 1)]

def evenFields : List Task :=
  coreFields (evenBank ∘ EvenRAM.coreBank) ++ moveFields (evenBank ∘ EvenRAM.emitBank) ++
    [(evenBank (EvenRAM.emitBank EmitRAM.dest), pbase 33)]

abbrev adjustBank : Fin 22 → Fin CoreSize := oddBank ∘ Odd.FourChoiceRAM.SolverRAM.adjustBank
abbrev crossBank : Fin 22 → Fin CoreSize := oddBank ∘ Odd.FourChoiceRAM.SolverRAM.prefixBank

def adjustFields : List Task :=
  [(adjustBank Odd.FourChoiceRAM.AdjustRAM.index, 0), (adjustBank Odd.FourChoiceRAM.AdjustRAM.cells, dim * dim),
   (adjustBank Odd.FourChoiceRAM.AdjustRAM.columns, dim), (adjustBank Odd.FourChoiceRAM.AdjustRAM.colors, pbase 1),
   (adjustBank Odd.FourChoiceRAM.AdjustRAM.rowFlags, pbase 4), (adjustBank Odd.FourChoiceRAM.AdjustRAM.colFlags, pbase 5),
   (adjustBank Odd.FourChoiceRAM.AdjustRAM.parities, pbase 7), (adjustBank Odd.FourChoiceRAM.AdjustRAM.pivot, pivot),
   (adjustBank Odd.FourChoiceRAM.AdjustRAM.table, Expr.var 5 + 1024), (adjustBank Odd.FourChoiceRAM.AdjustRAM.dest, pbase 0),
   (adjustBank Odd.FourChoiceRAM.AdjustRAM.one, 1), (adjustBank Odd.FourChoiceRAM.AdjustRAM.two, 2),
   (adjustBank Odd.FourChoiceRAM.AdjustRAM.four, 4), (adjustBank Odd.FourChoiceRAM.AdjustRAM.sixteen, 16)]

def crossFields : List Task :=
  [(crossBank Odd.FourChoiceRAM.PrefixRAM.flag, pivot), (crossBank Odd.FourChoiceRAM.PrefixRAM.zero, 0), (crossBank Odd.FourChoiceRAM.PrefixRAM.one, 1),
   (crossBank Odd.FourChoiceRAM.PrefixRAM.outRegister, pbase 33),
   (crossBank Odd.FourChoiceRAM.PrefixRAM.base0, pbase 22), (crossBank Odd.FourChoiceRAM.PrefixRAM.limit0, pbase 22 + 56),
   (crossBank Odd.FourChoiceRAM.PrefixRAM.base1, pbase 23), (crossBank Odd.FourChoiceRAM.PrefixRAM.limit1, pbase 23 + 56)]

def oddFields : List Task :=
  coreFields (oddBank ∘ Odd.FourChoiceRAM.SolverRAM.coreBank) ++ moveFields (oddBank ∘ Odd.FourChoiceRAM.SolverRAM.emitBank) ++
    adjustFields ++ crossFields

def fieldsAll (isOdd : Bool) : List Task :=
  passes.flatMap geometryFields ++ tailFields ++ if isOdd then oddFields else evenFields


private abbrev Small (p : Task) : Prop :=
  p.2.Arithmetic ∧ p.2.size ≤ 250 ∧ p.2.literalMax ≤ 1000000 ∧ 256 ≤ p.1.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small (b : Bool) (p : Task) (hp : p ∈ fieldsAll b) : Small p := by
  have h (b : Bool) : (fieldsAll b).all (fun p => decide
      (p.2.Arithmetic ∧ p.2.size ≤ 250 ∧ p.2.literalMax ≤ 1000000 ∧ 256 ≤ p.1.val)) = true := by
    cases b <;> decide
  exact of_decide_eq_true (List.all_eq_true.mp (h b) p hp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem distinct (b : Bool) : ((fieldsAll b).map Prod.fst).Nodup := by
  cases b <;> decide

private theorem small_bound (m : ℕ) : 1000000 ≤ limit m := by
  have h : 204160 = BlockTable.blockSize := by unfold BlockTable.blockSize; decide
  have hp : 612480 ≤ pitch m := by unfold pitch; rw [← h]; exact Nat.le_add_left ..
  have h' : 2 * pitch m ≤ base m 2 := by unfold base; exact Nat.le_add_left ..
  have h'' := (base_mono m (show 2 ≤ 40 by decide)).trans (show base m 40 ≤ limit m from Nat.le_add_right ..)
  omega

private theorem inputs_bound (m c : ℕ) (hc : c ≤ 1) : ∀ i, inputs m c i ≤ limit m := by
  have hm := dimensions_le_limit m
  have hL : m.log2 ≤ m := by rw [Nat.log2_eq_log_two]; exact Nat.log_le_self ..
  have hU : unitFor m ≤ m := (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hL)
  have hF : fixedEnd ≤ limit m := by unfold limit base; omega
  have hR : routeTable ≤ fixedEnd := by unfold fixedEnd; exact Nat.le_add_right ..
  intro i
  fin_cases i
  · exact (Nat.le_add_right ..).trans hm
  · exact hU.trans ((Nat.le_add_right ..).trans hm)
  · exact (by omega : m.log2 + 1 ≤ m + 159871).trans hm
  · exact hc.trans ((by omega : 1 ≤ m + 159871).trans hm)
  · exact hF
  · exact hR.trans hF

def regCode (b : Bool) : Code .standard CoreSize :=
  RAMRegisterInit.program RAMRegions.tmp (fieldsAll b) (fun p hp => by
    have := (small b p hp).2.1
    change 6 + p.2.size ≤ 40 * 512 + 1
    omega)

def regCost (b : Bool) : ℕ := RAMRegisterInit.cost (fieldsAll b)

def Loaded (m c : ℕ) (b : Bool) (x : Data CoreSize) : Prop :=
  ∀ p ∈ fieldsAll b, x.regs p.1 = p.2.eval (inputs m c)

theorem reg_exec {m c : ℕ} (b : Bool) (x : Data CoreSize) (hm : 0 < m) (hc : c ≤ 1)
    (h : ∀ i : Fin 6, x.regs (Fin.castLE (by decide) i) = inputs m c i) :
    ∃ y, ExecWithin (wordWidth m) (regCode b) x y (regCost b) ∧ y.mem = x.mem ∧ Loaded m c b y := by
  obtain ⟨y, hy, hm', hr, _⟩ := RAMRegisterInit.exec (scratch := 256) RAMRegions.tmp (fieldsAll b) x _
    (fun p hp => by have := (small b p hp).2.1; omega)
    (fun p hp => (small b p hp).2.2.2) (distinct b)
    (inputs m c) (fun i _ => h i)
    (fun p hp => by
      have h := small b p hp
      apply Expr.safe_of_bound h.1 _ (limit m) (inputs_bound m c hc)
        (h.2.2.1.trans (small_bound m))
      exact (geometry_fits hm).of_le (Nat.pow_le_pow_right (by omega) (h.2.1.trans (by decide))))
  exact ⟨y, hy, hm', hr⟩


end Rubik.Flat.FourChoice.RAMLayout.Startup
