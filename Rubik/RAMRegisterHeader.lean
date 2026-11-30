module

public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic

/-! Load a fixed-format descriptor into a bank of word-RAM registers. -/

@[expose] public section

namespace Rubik.RAMRegisterHeader

open Cslib.WordRAM

variable {r : ℕ}

def load (cursor one : Fin r) : List (Fin r) → Code .standard r
  | [] => .op (.copy cursor cursor)
  | d :: ds => .seq (ram[ d ← *cursor; cursor ← cursor + one ]) (load cursor one ds)

theorem exec {w : ℕ} (cursor one : Fin r) (x : Data r) (fields : List (Fin r × ℕ))
    (hd : (fields.map Prod.fst).Nodup) (hne : cursor ≠ one)
    (hfields : ∀ p ∈ fields, p.1 ≠ cursor ∧ p.1 ≠ one)
    (h1 : x.regs one = 1) (hmem : Block.HoldsList (x.regs cursor) (fields.map Prod.snd) x.mem)
    (hfit : Fits w (x.regs cursor + fields.length)) :
    ∃ y, ExecWithin w (load cursor one (fields.map Prod.fst)) x y (2 * fields.length + 1) ∧
      y.mem = x.mem ∧ y.regs cursor = x.regs cursor + fields.length ∧
      (∀ p ∈ fields, y.regs p.1 = p.2) ∧
      ∀ d, d ≠ cursor → d ∉ fields.map Prod.fst → y.regs d = x.regs d := by
  induction fields generalizing x with
  | nil =>
    refine ⟨x, ?_, rfl, by simp, by simp, fun _ _ _ => rfl⟩
    have he : x.set cursor (x.regs cursor) = x := by cases x; simp [Data.set]
    simpa only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.zero_add, load, he]
      using (ExecWithin.copy (x := x) (d := cursor) (s := cursor) (w := w))
  | cons p fields ih =>
    obtain ⟨d, v⟩ := p
    have ⟨hcur, hone⟩ := hfields (d, v) List.mem_cons_self
    have hread : x.mem (x.regs cursor) = v := by
      simpa only [List.map_cons, Nat.add_zero, List.getElem_cons_zero] using hmem.get 0 (by simp)
    let a := (x.set d v).set cursor (x.regs cursor + 1)
    have hnext : Fits w (x.regs cursor + 1) := hfit.of_le (by simp)
    have ha : ExecWithin w (ram[d ← *cursor; cursor ← cursor + one]) x a 2 := by
      ram_eval [a, hread, hcur, hcur.symm, hone, hone.symm, hne, hne.symm, h1, hnext]
    have hac : a.regs cursor = x.regs cursor + 1 := by simp [a]
    have har (j : Fin r) (hj : j ≠ cursor) (hj' : j ≠ d) : a.regs j = x.regs j := by
      simp only [a, Data.set_regs, Function.update_of_ne hj, Function.update_of_ne hj']
    obtain ⟨hf, hd'⟩ := List.nodup_cons.mp (show (d :: fields.map Prod.fst).Nodup from hd)
    have htail : Block.HoldsList (a.regs cursor) (fields.map Prod.snd) a.mem := by
      rw [hac]
      exact (Block.holdsList_append_iff.mp (show Block.HoldsList _ ([v] ++ fields.map Prod.snd) _ from hmem)).2
    obtain ⟨y, hy, hym, hyc, hyval, hyr⟩ := ih a hd'
      (fun p hp => hfields p (List.mem_cons_of_mem _ hp)) ((har one hne.symm hone.symm).trans h1) htail
      (by rw [hac]; exact hfit.of_le (by simp; omega))
    refine ⟨y, (ha.seq hy).mono (by simp; omega), hym, ?_, ?_, ?_⟩
    · rw [hyc, hac, List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hyr d hcur hf]; simp [a, hcur]
      · exact hyval p hp
    · intro j hj hj'
      simp only [List.map_cons, List.mem_cons, not_or] at hj'
      exact (hyr j hj hj'.2).trans (har j hj hj'.1)

def stream (cursor stop one : Fin r) (registers : List (Fin r)) (body : Code .standard r) :
    Code .standard r := .loop (.lt cursor stop) (.seq (load cursor one registers) body)

/-- Process fixed-width descriptors with a verified callback and a cost bound per record. -/
theorem exec_stream {w n base : ℕ} (cursor stop one : Fin r) (registers : List (Fin r))
    (body : Code .standard r) (fields : Fin n → List (Fin r × ℕ)) (P : ℕ → Data r → Prop)
    (cost remaining : ℕ → ℕ) (x : Data r)
    (hne : cursor ≠ one) (hd : registers.Nodup) (hp : 0 < registers.length)
    (hreg : ∀ i : Fin n, (fields i).map Prod.fst = registers)
    (hsafe : ∀ a ∈ registers, a ≠ cursor ∧ a ≠ one)
    (hspace : Fits w (base + n * registers.length))
    (hcost : ∀ j < n, 2 * registers.length + 3 + cost j + remaining (j + 1) ≤ remaining j)
    (hmem : ∀ i : Fin n, ∀ z, P i.val z →
      Block.HoldsList (base + i.val * registers.length) ((fields i).map Prod.snd) z.mem)
    (hbody : ∀ i : Fin n, ∀ z a, P i.val z → a.mem = z.mem →
      a.regs cursor = base + (i.val + 1) * registers.length →
      a.regs stop = base + n * registers.length → a.regs one = 1 →
      (∀ j, j ≠ cursor → j ∉ registers → a.regs j = z.regs j) →
      (∀ p ∈ fields i, a.regs p.1 = p.2) →
      ∃ y, ExecWithin w body a y (cost i.val) ∧ P (i.val + 1) y ∧
        y.regs cursor = a.regs cursor ∧ y.regs stop = a.regs stop ∧ y.regs one = a.regs one)
    (hstop : stop ≠ cursor) (hstop' : stop ∉ registers)
    (hx : P 0 x) (hc : x.regs cursor = base) (hn : x.regs stop = base + n * registers.length)
    (h1 : x.regs one = 1) :
    ∃ y, ExecWithin w (stream cursor stop one registers body) x y (remaining 0 + 2) ∧ P n y := by
  let s := registers.length
  let I (y : Data r) := ∃ k ≤ n, P k y ∧ y.regs cursor = base + k * s ∧
    y.regs stop = base + n * s ∧ y.regs one = 1
  let Φ (y : Data r) := remaining ((y.regs cursor - base) / s)
  have hΦ {y : Data r} {k : ℕ} (h : y.regs cursor = base + k * s) : Φ y = remaining k := by
    simp only [Φ, h, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (show 0 < s from hp)]
  have hI : I x := ⟨0, Nat.zero_le _, hx, by simpa using hc, hn, h1⟩
  obtain ⟨y, hy, ⟨k, hk, hyP, hyc, hyn, _⟩, hlast⟩ := ExecWithin.loop_potential
    (cond := .lt cursor stop) (body := .seq (load cursor one registers) body) I Φ (by
      intro z hz ht
      obtain ⟨j, hj, hzP, hzc, hzn, hz1⟩ := hz
      have hj' : j < n := by
        by_contra! h
        have he : j = n := by omega
        simp [Cond.Holds, hzc, hzn, he] at ht
      let i : Fin n := ⟨j, hj'⟩
      have hfLen : (fields i).length = s := by
        change (fields i).length = registers.length
        rw [← hreg i, List.length_map]
      have hnext : z.regs cursor + (fields i).length = base + (j + 1) * s := by
        rw [hzc, hfLen, Nat.succ_mul]; omega
      obtain ⟨a, ha, ham, hac, hvals, haFrame⟩ := exec cursor one z (fields i) (hreg i ▸ hd)
        hne (fun p h => hsafe p.1 (hreg i ▸ List.mem_map_of_mem h)) hz1
        (by rw [hzc]; exact hmem i z hzP)
        (by rw [hnext]; exact hspace.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj') _))
      rw [hreg i, hfLen] at ha
      have hac' := hac.trans hnext
      have han : a.regs stop = base + n * s :=
        (haFrame stop hstop (by rwa [hreg i])).trans hzn
      have ha1 : a.regs one = 1 := (haFrame one hne.symm (by
        rw [hreg i]
        exact fun h => (hsafe one h).2 rfl)).trans hz1
      obtain ⟨q, hq, hqP, hqc, hqn, hq1⟩ := hbody i z a hzP ham hac' han ha1
        (fun j hj hn => haFrame j hj (by rwa [hreg i])) hvals
      have hqc' := hqc.trans hac'
      have hpay := hcost j hj'
      refine ⟨q, _, ha.seq hq, ⟨j + 1, hj', hqP, hqc', hqn.trans han, hq1.trans ha1⟩, ?_⟩
      rw [hΦ hqc', hΦ hzc]
      change 2 * s + 1 + cost j + 2 + remaining (j + 1) ≤ remaining j
      omega) hI
  have hk' : n ≤ k := by
    by_contra! h
    apply hlast
    simp only [Cond.holds_lt, hyc, hyn, Nat.add_lt_add_iff_left]
    exact Nat.mul_lt_mul_of_pos_right h hp
  have he : k = n := by omega
  exact ⟨y, by simpa only [stream, hΦ (k := 0) (by simpa using hc)] using hy, he ▸ hyP⟩

end Rubik.RAMRegisterHeader
