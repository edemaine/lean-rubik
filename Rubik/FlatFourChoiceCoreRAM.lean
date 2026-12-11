module

public import Rubik.FlatFourChoicePrepRAM
public import Rubik.FlatFourChoiceTagPassRAM
public import Rubik.FlatTernaryPlanesRAM
public import Rubik.FlatFourChoiceStageSound
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic

/-! Compose row preparation, cell tagging, column routing, and expansion
into the three read-only planes used by move emission. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.CoreRAM

open Cslib.WordRAM

def prepBank (i : Fin 74) : Fin 159 := Fin.castLE (by decide) i
def tagBank (i : Fin 16) : Fin 159 := Fin.castLE (by decide) (Fin.natAdd 74 i)
def routeBank (i : Fin 54) : Fin 159 := Fin.castLE (by decide) (Fin.natAdd 90 i)
def planesBank (i : Fin 15) : Fin 159 := Fin.natAdd 144 i

private theorem prepBank_inj : Function.Injective prepBank := Fin.castLE_injective (by decide)
private theorem tagBank_inj : Function.Injective tagBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem routeBank_inj : Function.Injective routeBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
private theorem planesBank_inj : Function.Injective planesBank := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def prepare : Code .standard 159 :=
  .seq (PrepRAM.code.rename prepBank) (TagPassRAM.code.rename tagBank)

def route : Code .standard 159 :=
  .seq (RoutePassRAM.code.rename routeBank) (Rubik.Flat.Ternary.PlanesRAM.code.rename planesBank)

def code : Code .standard 159 := .seq prepare route

structure Layout (m u : ℕ) where
  prep : PrepRAM.Layout m u
  tagHeader : ℕ
  rawSource : ℕ
  taggedBoard : ℕ
  tagTable : ℕ
  routeHeader : ℕ
  routeScratch : ℕ
  packedLabels : ℕ
  columns : RoutePassRAM.BlockID m u → GatherRouteRAM.Layout
  planesHeader : ℕ
  planes : ℕ
  planesTable : ℕ

def Picks {m u : ℕ} (q : Board (Fin m) (Fin m)) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin m, mem (base + i.val) = (Deterministic.preparation q u i).val

def Tagged {m u : ℕ} (q : Board (Fin m) (Fin m)) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i j : Fin m, mem (RoutePassRAM.taggedSlot base i j) =
    RouteLabelsRAM.taggedOrbit (Conjugated.parity (i.val / wide u))
      (Conjugated.parity (i.val / dense u)) (Deterministic.prepared q u i j)

def Packed {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) (base : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  ∀ i j : Fin m, RoutePassRAM.Label (Deterministic.prepared q u) hu i j
    (mem (RoutePassRAM.physicalSlot base i j))

def ReadyPlanes {m u : ℕ} (q : Board (Fin m) (Fin m)) (hu : 0 < u) (base : ℕ)
    (mem : ℕ → ℕ) : Prop :=
  ∀ p : Fin 3, StageRAM.PlaneExact base p (StageRAM.stageHit (Deterministic.prepared q u) hu p) mem

structure Input {m u : ℕ} (l : Layout m u) (W : ℕ) (q : Board (Fin m) (Fin m)) (hu : 0 < u)
    (x : Data 159) : Prop where
  prep : PrepRAM.Input l.prep W q (x.comap prepBank)
  picksBelowTags : l.prep.picks + m ≤ l.taggedBoard
  picksBelowRoute : l.prep.picks + m ≤ l.routeScratch
  picksBelowPlanes : l.prep.picks + m ≤ l.planes
  tag : ∀ y : Data 16, y.regs = (x.comap tagBank).regs →
    (∀ a < l.prep.picks, y.mem a = x.mem a) → Picks (u := u) q l.prep.picks y.mem →
    TagPassRAM.Input (u := u) q W l.tagHeader l.rawSource l.prep.picks l.taggedBoard l.tagTable y
  route : ∀ y : Data 54, y.regs = (x.comap routeBank).regs →
    (∀ a < l.prep.picks, y.mem a = x.mem a) → Tagged (u := u) q l.taggedBoard y.mem →
    RoutePassRAM.Input (Deterministic.prepared q u) W l.routeHeader l.taggedBoard l.routeScratch
      l.packedLabels l.columns y
  planes : ∀ y : Data 15, y.regs = (x.comap planesBank).regs →
    (∀ a < l.prep.picks, y.mem a = x.mem a) → Packed q hu l.packedLabels y.mem →
    Rubik.Flat.Ternary.PlanesRAM.InputWith m W l.planesHeader l.packedLabels l.planes l.planesTable StageRAM.planeEntry y

private theorem preserve_picks {m u : ℕ} {q : Board (Fin m) (Fin m)} {base stop : ℕ}
    {a b : ℕ → ℕ} (h : Picks (u := u) q base a) (hb : base + m ≤ stop)
    (hmem : ∀ p < stop, b p = a p) : Picks (u := u) q base b :=
  fun i => (hmem _ ((Nat.add_lt_add_left i.isLt _).trans_le hb)).trans (h i)


private theorem prepare_exec {m u W : ℕ} (l : Layout m u) (q : Board (Fin m) (Fin m))
    (x : Data 159) (hu : 0 < u) (h : Input l W q hu x) (hm : 0 < m) (hw : wide u ≤ m) :
    ∃ y, ExecWithin W prepare x y (7985 * m ^ 2 + 4) ∧
      Picks (u := u) q l.prep.picks y.mem ∧ Tagged (u := u) q l.taggedBoard y.mem ∧
      (∀ a < l.prep.picks, y.mem a = x.mem a) ∧
      (y.comap routeBank).regs = (x.comap routeBank).regs ∧
      (y.comap planesBank).regs = (x.comap planesBank).regs := by
  obtain ⟨a, ha, ⟨haPicks, haMem⟩, haReg⟩ := ExecWithin.rename_post prepBank_inj
    (PrepRAM.exec l.prep q (x.comap prepBank) h.prep hm hu hw)
  have ht : (a.comap tagBank).regs = (x.comap tagBank).regs := funext (fun i =>
    haReg _ (fun j he => by have hv := congrArg Fin.val he; change j.val = 74 + i.val at hv; omega))
  obtain ⟨y, hy, ⟨hyTag, hyMem⟩, hyReg⟩ := ExecWithin.rename_post tagBank_inj
    (TagPassRAM.exec q (a.comap tagBank) (h.tag _ ht haMem haPicks) hm)
  have hread (p : ℕ) (hp : p < l.prep.picks) : y.mem p = x.mem p := by
    have hb := h.picksBelowTags
    exact (hyMem p (by omega)).trans (haMem p hp)
  refine ⟨y, (ha.seq hy).mono (by omega), preserve_picks haPicks h.picksBelowTags hyMem,
    hyTag, hread, ?_, ?_⟩
  · funext i
    change y.regs (routeBank i) = x.regs (routeBank i)
    rw [hyReg _ (fun j he => by have hv := congrArg Fin.val he; change 74 + j.val = 90 + i.val at hv; omega)]
    exact haReg _ (fun j he => by have hv := congrArg Fin.val he; change j.val = 90 + i.val at hv; omega)
  · funext i
    change y.regs (planesBank i) = x.regs (planesBank i)
    rw [hyReg _ (fun j he => by have hv := congrArg Fin.val he; change 74 + j.val = 144 + i.val at hv; omega)]
    exact haReg _ (fun j he => by have hv := congrArg Fin.val he; change j.val = 144 + i.val at hv; omega)

private theorem route_exec {m u W : ℕ} (l : Layout m u) (q : Board (Fin m) (Fin m))
    (x a : Data 159) (hu : 0 < u) (h : Input l W q hu x) (hu64 : 64 ≤ u) (hw : wide u ≤ m)
    (hp : Picks (u := u) q l.prep.picks a.mem) (ht : Tagged (u := u) q l.taggedBoard a.mem)
    (hMem : ∀ p < l.prep.picks, a.mem p = x.mem p)
    (hRoute : (a.comap routeBank).regs = (x.comap routeBank).regs)
    (hPlanes : (a.comap planesBank).regs = (x.comap planesBank).regs) :
    ∃ y, ExecWithin W route a y (984 * m ^ 2 + 4) ∧
      Picks (u := u) q l.prep.picks y.mem ∧ ReadyPlanes q hu l.planes y.mem ∧
      ∀ p < l.prep.picks, y.mem p = x.mem p := by
  obtain ⟨b, hb, ⟨hPacked, hbMem⟩, hbReg⟩ := ExecWithin.rename_post routeBank_inj
    (RoutePassRAM.exec (Deterministic.prepared q u) l.columns (a.comap routeBank)
      (h.route _ hRoute hMem ht) hu hu64 hw)
  have hframe (p : ℕ) (hp : p < l.prep.picks) : b.mem p = x.mem p := by
    have hs := h.picksBelowRoute
    exact (hbMem p (by omega)).trans (hMem p hp)
  have hreg : (b.comap planesBank).regs = (x.comap planesBank).regs := by
    funext i
    change b.regs (planesBank i) = x.regs (planesBank i)
    rw [hbReg _ (fun j he => by have hv := congrArg Fin.val he; change 90 + j.val = 144 + i.val at hv; omega)]
    exact congrFun hPlanes i
  obtain ⟨y, hy, ⟨hyPlanes, hyMem⟩, _⟩ := ExecWithin.rename_post planesBank_inj
    (Rubik.Flat.Ternary.PlanesRAM.execWith (b.comap planesBank) (h.planes _ hreg hframe hPacked))
  refine ⟨y, (hb.seq hy).mono (by omega), preserve_picks
    (preserve_picks hp h.picksBelowRoute hbMem) h.picksBelowPlanes hyMem, ?_, ?_⟩
  · intro p i j c
    exact (hyPlanes (p, c) i j).trans (StageRAM.entry_eq_decide _ hu i j p c _ (hPacked i j))
  · intro p hp
    have hs := h.picksBelowPlanes
    exact (hyMem p (by omega)).trans (hframe p hp)

theorem exec {m u W : ℕ} (l : Layout m u) (q : Board (Fin m) (Fin m))
    (x : Data 159) (hu : 0 < u) (h : Input l W q hu x) (hm : 0 < m) (hu64 : 64 ≤ u) (hw : wide u ≤ m) :
    ∃ y, ExecWithin W code x y (8969 * m ^ 2 + 8) ∧
      Picks (u := u) q l.prep.picks y.mem ∧ ReadyPlanes q hu l.planes y.mem ∧
      ∀ p < l.prep.picks, y.mem p = x.mem p := by
  obtain ⟨a, ha, hp, ht, hm, hr, hs⟩ := prepare_exec l q x hu h hm hw
  obtain ⟨y, hy, hyPicks, hyPlanes, hyMem⟩ := route_exec l q x a hu h hu64 hw hp ht hm hr hs
  exact ⟨y, (ha.seq hy).mono (by omega), hyPicks, hyPlanes, hyMem⟩

end Rubik.Flat.FourChoice.CoreRAM
