module

public import Rubik.CenterGreedy
public import Rubik.Slotnet61OrbitLookup
import Mathlib.Tactic

/-! A fixed lookup table gives a repair template for one orbit. Its entries
are independent of the cube dimensions and the strip geometry. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.RepairTemplate

open Network

def instantiate {m : ℕ} (d e : Fin (m + 1)) (word : List (Move 2)) : List (Move m) :=
  word.map (mapMove (instantiateDepth d e))

def Realizes (word : List (Move 2)) (p : Equiv.Perm (Fin 24)) : Prop :=
  ∀ (m : ℕ) (d e : Fin (m + 1)), d ≠ 0 → e ≠ 0 → d ≠ e →
    (∀ k : Fin 24, eval permutation (instantiate d e word) (speffz d e k) = speffz d e (p k)) ∧
    ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) →
      eval permutation (instantiate d e word) s = s

theorem realize_append {a b : List (Move 2)} {p q : Equiv.Perm (Fin 24)}
    (ha : Realizes a p) (hb : Realizes b q) : Realizes (a ++ b) (q * p) := by
  intro m d e hd he hde
  obtain ⟨haOn, haOff⟩ := ha m d e hd he hde
  obtain ⟨hbOn, hbOff⟩ := hb m d e hd he hde
  have hcat : instantiate d e (a ++ b) = instantiate d e a ++ instantiate d e b := List.map_append
  constructor
  · intro k
    rw [hcat, eval_append, Equiv.Perm.mul_apply, haOn, hbOn]
    rfl
  · intro s hs
    rw [hcat, eval_append, Equiv.Perm.mul_apply, haOff s hs, hbOff s hs]

theorem realize_cycle {p : Equiv.Perm (Fin 24)} (hp : UsableCycle orbitTarget p) :
    ∃ word : List (Move 2), word.length ≤ 12 ∧ Realizes word p := by
  obtain ⟨t, ht, rfl⟩ := usableCycle_representation hp
  have hc := centerCycleWord_correct t ht
  simp only [checkCenterCycle, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
  exact ⟨centerCycleWord t, hc.1.1, fun _ _ _ hd he hde =>
    let h := instantiate_centerCycleWord hd he hde t ht
    ⟨h.1, h.2.1⟩⟩

theorem realize_cycles (ps : List (Equiv.Perm (Fin 24))) (hp : ∀ p ∈ ps, UsableCycle orbitTarget p) :
    ∃ word : List (Move 2), word.length ≤ 12 * ps.length ∧ Realizes word (eval id ps) := by
  induction ps with
  | nil => exact ⟨[], by simp, fun _ _ _ _ _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  | cons p ps ih =>
    obtain ⟨a, ha, hp'⟩ := realize_cycle (hp p List.mem_cons_self)
    obtain ⟨b, hb, hps⟩ := ih (fun q h => hp q (List.mem_cons_of_mem _ h))
    refine ⟨a ++ b, by simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega, ?_⟩
    simpa only [eval_cons, id_eq] using realize_append hp' hps

def Correct (q : BalancedColoring) (word : List (Move 2)) : Prop :=
  word.length ≤ 144 ∧ ∃ p, Realizes word p ∧ permute p q.val = orbitTarget

theorem repair_exists (q : BalancedColoring) : ∃ word, Correct q word := by
  obtain ⟨p, hp⟩ := q.property
  have hq : Balanced orbitTarget q.val := by
    rw [hp]
    exact balanced_permute _ _ (fun _ => rfl) p.symm
  have hf (c : Color) : 2 ≤ (fiber orbitTarget c).card := by fin_cases c <;> decide
  obtain ⟨ps, hps, hsolve, hlen⟩ := greedy_solve orbitTarget q.val hq hf
  obtain ⟨word, hw, hrealize⟩ := realize_cycles ps hps
  have hcard := Finset.card_le_univ (wrong orbitTarget q.val)
  rw [Fintype.card_fin] at hcard
  exact ⟨word, by omega, eval id ps, hrealize, hsolve⟩

noncomputable def repair (q : BalancedColoring) : List (Move 2) := (repair_exists q).choose

theorem repair_correct (q : BalancedColoring) : Correct q (repair q) := (repair_exists q).choose_spec

theorem repair_instantiated {m : ℕ} {d e : Fin (m + 1)} (hd : d ≠ 0) (he : e ≠ 0)
    (hne : d ≠ e) (q : BalancedColoring) (state : State m)
    (hq : faceIndex ∘ orbitColor d e state = q.val) :
    let word := instantiate d e (repair q)
    word.length ≤ 144 ∧
      orbitColor d e (execute word state) = orbitColor d e solved ∧
      ∀ s : Sticker m, (∀ k : Fin 24, speffz d e k ≠ s) → eval permutation word s = s := by
  let word := instantiate d e (repair q)
  obtain ⟨hlen, p, hp, hsolve⟩ := repair_correct q
  obtain ⟨hon, hoff⟩ := hp m d e hd he hne
  refine ⟨by simpa only [word, instantiate, List.length_map] using hlen, ?_, hoff⟩
  funext k
  have hback : (eval permutation word).symm (speffz d e k) = speffz d e (p.symm k) := by
    apply (Equiv.symm_apply_eq _).mpr
    rw [hon, Equiv.apply_symm_apply]
  apply faceIndex_injective
  change faceIndex (state ((eval permutation word).symm (speffz d e k))) = faceIndex (solved (speffz d e k))
  rw [hback]
  exact (congrFun hq (p.symm k)).trans ((congrFun hsolve k).trans (congrFun (labeled_solved_orbit d e) k).symm)

open IntegerScores in
noncomputable def forKey (alphabet : Fin letters → EvenWires) (key : OrbitLookup.Key) : List (Move 2) := by
  classical
  exact if h : Reorders orbitTarget (orbitOfKey key.orbit.val) then
    repair (localColoring (key.order.val = 1) ⟨_, h⟩ (alphabet key.column) (alphabet key.row))
  else []

open IntegerScores in
theorem forKey_query (alphabet : Fin letters → EvenWires) (rowFirst : Bool) (column row : Fin letters)
    (q : BalancedColoring) :
    forKey alphabet (OrbitLookup.query rowFirst column row q.val) =
      repair (localColoring rowFirst q (alphabet column) (alphabet row)) := by
  obtain ⟨q, hq⟩ := q
  let key := OrbitLookup.query rowFirst column row q
  have he : orbitOfKey key.orbit.val = q := orbitOfKey_key q
  have hq' : Reorders orbitTarget (orbitOfKey key.orbit.val) := he.symm ▸ hq
  change forKey alphabet key = _
  rw [forKey, dite_eq_left hq', show (⟨orbitOfKey key.orbit.val, hq'⟩ : BalancedColoring) = ⟨q, hq⟩ from Subtype.ext he]
  cases rowFirst <;> rfl

end Rubik.Cube.Slotnet61.RepairTemplate
