module

public import Rubik.Slotnet61LookaheadEmit
public import Rubik.Slotnet61RoutePass
import Mathlib.Tactic

/-! The certified lookahead policy can occupy the same fixed lookup table
as a basic Slotnet policy. The native route pass then writes all refined
stage masks in quadratic time. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.Lookahead.RouteRAM

open Cslib.WordRAM IntegerScores Network

/-- Pack the bits that describe the physical branch at each refined stage. -/
noncomputable def maskWord (policy : RoutingPolicy) (q : BalancedColoring) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 61 => bitAt policy q (refinedStageAt i))).toNat

theorem maskWord_bit (policy : RoutingPolicy) (q : BalancedColoring) (i : Fin 61) :
    (maskWord policy q).testBit i.val = bitAt policy q (refinedStageAt i) := by
  change (BitVec.ofBoolListLE (List.ofFn fun j : Fin 61 =>
    bitAt policy q (refinedStageAt j))).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some, Fin.eta]

noncomputable def value (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires)
    (k : OrbitLookup.Key) : ℕ := by
  classical
  exact if h : Reorders orbitTarget (orbitOfKey k.orbit.val) then
    maskWord policy (localColoring (k.order.val = 1) ⟨_, h⟩ (alphabet k.column) (alphabet k.row))
  else 0

theorem value_lt (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key) :
    value policy alphabet k < 2 ^ 61 := by
  unfold value
  split
  · unfold maskWord
    apply LT.lt.trans_le (BitVec.isLt _)
    rw [List.length_ofFn]
  · decide

noncomputable def table (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires) : ℕ → ℕ :=
  Function.extend OrbitLookup.Key.index (value policy alphabet) (fun _ => 0)

theorem table_index (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires) (k : OrbitLookup.Key) :
    table policy alphabet k.index = value policy alphabet k :=
  OrbitLookup.Key.index_injective.extend_apply _ _ k

theorem value_query (policy : RoutingPolicy) (alphabet : Fin letters → EvenWires)
    (rowFirst : Bool) (column row : Fin letters) (q : BalancedColoring) :
    value policy alphabet (OrbitLookup.query rowFirst column row q.val) =
      maskWord policy (localColoring rowFirst q (alphabet column) (alphabet row)) := by
  rcases q with ⟨q, hq⟩
  let k := OrbitLookup.query rowFirst column row q
  have he : orbitOfKey k.orbit.val = q := orbitOfKey_key q
  have hq' : Reorders orbitTarget (orbitOfKey k.orbit.val) := he.symm ▸ hq
  change value policy alphabet k = _
  rw [value, dite_eq_left hq']
  have hc : (⟨orbitOfKey k.orbit.val, hq'⟩ : BalancedColoring) = ⟨q, hq⟩ := Subtype.ext he
  rw [hc]
  cases rowFirst <;> rfl

theorem mappedWord_bit {m : ℕ} (policy : RoutingPolicy) (scramble : List (Move m))
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters)
    (r c : Fin m) (hne : r ≠ c) (i : Fin 61) :
    (RoutePass.mappedWord (execute scramble solved) (value policy alphabet) sample
      (r.val * m + c.val)).testBit i.val =
      choicesFor policy (scramble ++ sampleRows (alphabet ∘ sample)) (refinedStageAt i) c.succ r.succ := by
  rw [RoutePass.mappedWord_at, CenterPlanRAM.cellColors, ite_eq_right hne.symm]
  change (value policy alphabet (OrbitLookup.query (decide (r < c)) (sample c) (sample r)
    (reachableColoring c.succ r.succ scramble).val)).testBit i.val = _
  rw [value_query _ _ _ _ _ (reachableColoring c.succ r.succ scramble), maskWord_bit]
  change bitAt policy (localColoring (decide (r < c)) (reachableColoring c.succ r.succ scramble)
    ((alphabet ∘ sample) c) ((alphabet ∘ sample) r)) (refinedStageAt i) = _
  rw [← localColoring_eq scramble r c hne (alphabet ∘ sample)]
  rfl

theorem mappedWord_lt {m : ℕ} (policy : RoutingPolicy) (q : State m)
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) (j : ℕ) :
    RoutePass.mappedWord q (value policy alphabet) sample j < 2 ^ 61 := by
  unfold RoutePass.mappedWord
  split
  · exact value_lt _ _ _
  · decide

private theorem linear_lt {m : ℕ} (r c : Fin m) : r.val * m + c.val < m * m := by
  have hr := Nat.mul_le_mul_right m (Nat.succ_le_of_lt r.isLt)
  rw [Nat.succ_mul] at hr
  have := c.isLt
  omega

/-- With an installed fixed route table and the chosen permutation ranks,
the lookahead mask pass takes the same time as the basic mask pass. -/
theorem exec {m W raw ranks out tableBase : ℕ} (policy : RoutingPolicy) (scramble : List (Move m))
    (alphabet : Fin letters → EvenWires) (sample : Fin m → Fin letters) (x : Data 30)
    (hr : RoutePass.Registers x m raw ranks out tableBase) (hc : x.regs RoutePass.cursor = 0)
    (hinput : raw + 24 * (m * m) ≤ out) (hrank : ranks + m ≤ out)
    (htable : tableBase + OrbitLookup.tableLength ≤ out ∨ out + m * m ≤ tableBase)
    (hw : Fits W (tableBase + OrbitLookup.tableLength)) (hout : Fits W (out + m * m))
    (hcolors : CenterPlanRAM.InputColors raw (execute scramble solved) x.mem)
    (hchoices : ∀ j : Fin m, x.mem (ranks + j.val) = (sample j).val)
    (hkeys : ∀ i < OrbitLookup.tableLength, x.mem (tableBase + i) = table policy alphabet i) :
    ∃ y, ExecWithin W RoutePass.code x y (204 * m ^ 2 + 2) ∧
      (∀ r c : Fin m, r ≠ c → ∀ i : Fin 61,
        (y.mem (out + (r.val * m + c.val))).testBit i.val =
          choicesFor policy (scramble ++ sampleRows (alphabet ∘ sample)) (refinedStageAt i) c.succ r.succ) ∧
      (∀ j < m * m, y.mem (out + j) < 2 ^ 61) ∧
      ∀ a, a < out ∨ out + m * m ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, he, hm, hf⟩ := RoutePass.exec_values (execute scramble solved) (value policy alphabet)
    sample x hr hc hinput hrank htable hw hout hcolors hchoices
    (fun k => (hkeys k.index k.index_lt).trans (table_index policy alphabet k))
  refine ⟨y, by simpa only [pow_two] using he, ?_, ?_, hf⟩
  · intro r c hne i
    rw [hm _ (linear_lt r c), mappedWord_bit policy scramble alphabet sample r c hne i]
  · intro j hj
    rw [hm j hj]
    exact mappedWord_lt _ _ _ _ _

end Rubik.Cube.Slotnet61.Lookahead.RouteRAM
