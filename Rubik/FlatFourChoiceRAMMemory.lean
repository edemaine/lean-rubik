module

public import Rubik.FlatFourChoiceRAMLayout
import Mathlib.Tactic

/-! The raw encoding and fixed tables required by the flat solver. The
conditional-score tables and geometry records occupy separate RAM ranges. -/

@[expose] public section

namespace Rubik.Flat.FourChoice.RAMLayout

open Cslib.WordRAM BlockTable

attribute [local irreducible] blockSize fixedEnd routeTable

def flagAddr (p r : Bool) (a : Fin 12) (k : Fin 3) (v : ℕ) : ℕ :=
  flagTable + 576 * (2 * p.toNat + r.toNat) + 16 * k.val + 48 * a.val + v

def tagAddr (p r : Bool) (a : Fin 12) (v : ℕ) : ℕ :=
  tagTable + 192 * (2 * p.toNat + r.toNat) + 16 * a.val + v

structure FixedTables (mem : ℕ → ℕ) : Prop where
  zero : mem 0 = 0
  flags : ∀ (p r : Bool) (a : Fin 12) (k : Fin 3) (v : ℕ), v < 16 →
    mem (flagAddr p r a k v) = RowFlagsRAM.flag p r a k v
  tag : ∀ (p r : Bool) (a : Fin 12) (v : ℕ), v < 16 →
    mem (tagAddr p r a v) = TagRAM.entry p r a v
  allowed : ∀ i < 65, mem (allowedTable + i) = RouteLabelsRAM.allowedWord i
  identity : ∀ i < 64, mem (identityTable + i) = i
  plane : ∀ (p : Rubik.Flat.Ternary.PlanesRAM.Field) (a : ℕ), a < 16 →
    mem (planeTable + (Rubik.Flat.Ternary.PlanesRAM.fieldID p).val * 16 + a) = StageRAM.planeEntry p a
  mask : ∀ i < 65536 ^ blockSize, mem (maskTable + i) = BlockLookupRAM.tableEntry i
  route : ∀ i < 1024, mem (routeTable + i) = RouteLabelsRAM.routeTable i
  odd : ∀ i < 1024, mem (oddTable + i) = Odd.FourChoiceRAM.AdjustRAM.entry i

def EvenColors {m : ℕ} (q : Board (Fin m) (Fin m)) (mem : ℕ → ℕ) : Prop :=
  ∀ i j, mem (base m 0 + i.val * m + j.val) = RowFlagsRAM.encodeOrbit (q i j)

structure OddColors {m : ℕ} (q : Odd.State m) (mem : ℕ → ℕ) : Prop where
  raw : ∀ i j, mem (base m 1 + i.val * m + j.val) = RowFlagsRAM.encodeOrbit (Odd.inner q i j)
  rows : ∀ (i : Fin m) s, mem (base m 2 + 2 * i.val + s.toNat) = (Odd.FourChoiceRAM.crossRowFlag q i s).toNat
  cols : ∀ (j : Fin m) s, mem (base m 3 + 2 * j.val + s.toNat) = (q none (some (j, s))).toNat
  packedRows : ∀ i : Fin m, mem (base m 4 + i.val) = Odd.FourChoiceRAM.AdjustRAM.pairWord (Odd.FourChoiceRAM.crossRowFlag q i)
  packedCols : ∀ j : Fin m, mem (base m 5 + j.val) = Odd.FourChoiceRAM.AdjustRAM.pairWord (fun s => q none (some (j, s)))
  pivot : mem (base m 6) = (q none none).toNat

def TailCells (m u : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k : Fin 3, ∀ t ≤ wide u, ∀ c ≤ cap k u + 1,
    mem (TailTablesRAM.tableBase (base m 13) u k + t * (cap k u + 2) + c) =
      Rubik.Flat.Ternary.TailChoice.ways (RowSelection.yes k) (cap k u) t c

structure Headers (m u : ℕ) (mem : ℕ → ℕ) : Prop where
  strips : ∀ t : PrepRAM.Strip m u, Block.HoldsList (base m 8 + t.val * 7)
    ((PrepRAM.fields ((prep m u).rowHeader t) (base m 25) m (PrepRAM.StripRows m u t).length).map Prod.snd) mem
  rows : ∀ i : Fin m, Block.HoldsList (base m 9 + i.val * 14)
    ((RowPassRAM.fields (RowGeometryRAM.layout (RAMLayout.rows m) m u i.val)).map Prod.snd) mem
  trials : ∀ i : Fin m, Block.HoldsList (base m 10 + i.val * 540)
    (RowChoiceRAM.trialWords (RowGeometryRAM.layout (RAMLayout.rows m) m u i.val).row u
      (RowGeometryRAM.remaining m u i.val)) mem
  commits : ∀ (i : Fin m) (k : Fin 3), Block.HoldsList (base m 11 + i.val * 33 + k.val * 11)
    ((Rubik.Flat.Ternary.CommitScanRAM.fields (RowStepRAM.commitLayout (RowGeometryRAM.layout (RAMLayout.rows m) m u i.val)) k).map Prod.snd) mem
  tails : ∀ k : Fin 3, Block.HoldsList (base m 12 + k.val * 8)
    ((TailTablesRAM.fields (base m 13) u k).map Prod.snd) mem
  tags : ∀ i : Fin m, Block.HoldsList (base m 14 + i.val * 7)
    ((TagPassRAM.fields m u (base m 0) (base m 24) (base m 27) tagTable i.val).map Prod.snd) mem
  routes : ∀ i : Fin (RoutePassRAM.count m u), Block.HoldsList (base m 15 + i.val * 34)
    ((RoutePassRAM.fields ((RAMLayout.routes m u).columns ((RoutePassRAM.blockAt m u) i))).map Prod.snd) mem
  planes : ∀ i : Fin (6 * m), Block.HoldsList (base m 16 + i.val * 8)
    ((Rubik.Flat.Ternary.PlanesRAM.fields (Rubik.Flat.Ternary.PlanesRAM.layout (base m 30) (base m 31) planeTable
      ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).1 ((Rubik.Flat.Ternary.PlanesRAM.fieldAt m) i).2)).map Prod.snd) mem
  parity : ∀ i : Fin m, mem (base m 7 + i.val) = (Conjugated.parity (i.val / wide u)).toNat

end Rubik.Flat.FourChoice.RAMLayout
