module

public import Rubik.Slotnet61LocalRouting
public import Rubik.Slotnet61IntegerScores
public import Rubik.OrbitRAM
import Mathlib.Tactic

/-! Pack a local routing query into a fixed-size table. One lookup gives
all sixty-one stage bits after the two sampled row words. -/

@[expose] public section

namespace Rubik.Cube.Slotnet61.OrbitLookup

open Cslib.WordRAM IntegerScores Network

structure Key where
  order : Fin 2
  column : Fin letters
  row : Fin letters
  orbit : Fin (6 ^ 24)

def Key.prefix (k : Key) : ℕ := k.order.val * letters + k.column.val
def Key.lettersIndex (k : Key) : ℕ := k.prefix * letters + k.row.val
def Key.index (k : Key) : ℕ := k.lettersIndex * 6 ^ 24 + k.orbit.val
def tableLength : ℕ := 2 * letters * letters * 6 ^ 24

private theorem combine_lt {a v d B : ℕ} (ha : a < B) (hv : v < d) :
    a * d + v < B * d := by
  calc
    _ < (a + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ha)

theorem Key.index_lt (k : Key) : k.index < tableLength :=
  combine_lt (combine_lt (combine_lt k.order.isLt k.column.isLt) k.row.isLt) k.orbit.isLt

private theorem combine_inj {a b v w d : ℕ} (hv : v < d) (hw : w < d)
    (h : a * d + v = b * d + w) : a = b ∧ v = w := by
  have hm := congrArg (fun n : ℕ => n % d) h
  have hd := congrArg (fun n : ℕ => n / d) h
  rw [Nat.add_comm (a * d), Nat.add_comm (b * d), Nat.mul_comm a d, Nat.mul_comm b d] at hm hd
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at hm
  have hp : 0 < d := by omega
  simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hw, Nat.zero_add] at hd
  exact ⟨hd, hm⟩

theorem Key.index_injective : Function.Injective Key.index := by
  intro a b h
  have h₀ := combine_inj a.orbit.isLt b.orbit.isLt h
  have h₁ := combine_inj a.row.isLt b.row.isLt h₀.1
  have h₂ := combine_inj a.column.isLt b.column.isLt h₁.1
  cases a
  cases b
  congr
  · exact Fin.ext h₂.1
  · exact Fin.ext h₂.2
  · exact Fin.ext h₁.2
  · exact Fin.ext h₀.2

noncomputable def maskWord (q : BalancedColoring) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 61 => routeBit q (stageAt i))).toNat

theorem maskWord_testBit (q : BalancedColoring) (i : Fin 61) :
    (maskWord q).testBit i.val = routeBit q (stageAt i) := by
  change (BitVec.ofBoolListLE (List.ofFn fun j : Fin 61 => routeBit q (stageAt j))).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some, Fin.eta]

noncomputable def value (alphabet : Fin letters → EvenWires) (k : Key) : ℕ := by
  classical
  exact if h : Reorders orbitTarget (orbitOfKey k.orbit.val) then
    maskWord (localColoring (k.order.val = 1) ⟨_, h⟩ (alphabet k.column) (alphabet k.row))
  else 0

theorem value_lt (alphabet : Fin letters → EvenWires) (k : Key) :
    value alphabet k < 2 ^ 61 := by
  unfold value
  split
  · simpa only [maskWord, List.length_ofFn] using
      (BitVec.ofBoolListLE (List.ofFn fun i : Fin 61 =>
        routeBit (localColoring (k.order.val = 1) ⟨_, ‹_›⟩ (alphabet k.column) (alphabet k.row))
          (stageAt i))).isLt
  · decide

noncomputable def table (alphabet : Fin letters → EvenWires) : ℕ → ℕ :=
  Function.extend Key.index (value alphabet) (fun _ => 0)

theorem table_index (alphabet : Fin letters → EvenWires) (k : Key) :
    table alphabet k.index = value alphabet k := Key.index_injective.extend_apply _ _ k

def query (rowFirst : Bool) (column row : Fin letters) (q : Fin 24 → Color) : Key :=
  ⟨⟨rowFirst.toNat, by cases rowFirst <;> decide⟩, column, row, ⟨orbitKey q, orbitKey_lt q⟩⟩

theorem value_query (alphabet : Fin letters → EvenWires) (rowFirst : Bool)
    (column row : Fin letters) (q : BalancedColoring) :
    value alphabet (query rowFirst column row q.val) =
      maskWord (localColoring rowFirst q (alphabet column) (alphabet row)) := by
  rcases q with ⟨q, hq⟩
  let k := query rowFirst column row q
  have he : orbitOfKey k.orbit.val = q := orbitOfKey_key q
  have hq' : Reorders orbitTarget (orbitOfKey k.orbit.val) := he.symm ▸ hq
  change value alphabet k = _
  rw [value, dite_eq_left hq']
  have hc : (⟨orbitOfKey k.orbit.val, hq'⟩ : BalancedColoring) = ⟨q, hq⟩ := Subtype.ext he
  rw [hc]
  cases rowFirst <;> rfl

theorem value_routeBit {m : ℕ} (alphabet : Fin letters → EvenWires)
    (scramble : List (Move m)) (r c : Fin m) (hrc : r ≠ c) (ranks : Fin m → Fin letters)
    (i : Fin 61) :
    (value alphabet (query (decide (r < c)) (ranks c) (ranks r)
      (reachableColoring c.succ r.succ scramble).val)).testBit i.val =
    choicesFor (scramble ++ sampleRows (alphabet ∘ ranks)) (stageAt i) c.succ r.succ := by
  rw [value_query, maskWord_testBit]
  change routeBit (localColoring (decide (r < c)) _ ((alphabet ∘ ranks) c) ((alphabet ∘ ranks) r)) _ = _
  rw [← localColoring_eq scramble r c hrc (alphabet ∘ ranks)]
  rfl

theorem value_pairBit {m : ℕ} (alphabet : Fin letters → EvenWires)
    (scramble : List (Move m)) (r c : Fin m) (hrc : r ≠ c)
    (column row : Fin letters) (i : Fin 61) (hi : i = 0 ∨ i = 1 ∨ i = 31) :
    (value alphabet (query (decide (r < c)) column row
      (reachableColoring c.succ r.succ scramble).val)).testBit i.val =
    pairBit i scramble r c (alphabet column) (alphabet row) := by
  rw [value_query, maskWord_testBit, routeBit_rare _ i hi, pairBit_local_eq i scramble r c hrc]

abbrev orderReg : Fin 9 := 0
abbrev columnReg : Fin 9 := 1
abbrev rowReg : Fin 9 := 2
abbrev orbitReg : Fin 9 := 3
abbrev alphabetSize : Fin 9 := 4
abbrev orbitSize : Fin 9 := 5
abbrev tableBase : Fin 9 := 6
abbrev address : Fin 9 := 7
abbrev output : Fin 9 := 8

def code : Code .standard 9 := ram[
  address ← orderReg * alphabetSize;
  address ← address + columnReg;
  address ← address * alphabetSize;
  address ← address + rowReg;
  address ← address * orbitSize;
  address ← address + orbitReg;
  address ← tableBase + address;
  output ← *address ]

private theorem arithmetic {W : ℕ} {f : BinOp} {i j : Fin 9} {x : Data 9} {v : ℕ}
    (he : f.eval (x.regs i) (x.regs j) = v) (hf : Fits W v) :
    ExecWithin W (.op (.bin f address i j)) x (x.set address v) 1 := by
  have hfit : Fits W (f.eval (x.regs i) (x.regs j)) := he.symm ▸ hf
  have hstep := ExecWithin.bin (x := x) (d := address) (f := f) hfit
  rw [he] at hstep
  exact hstep

theorem exec_value_frame {W base v : ℕ} (x : Data 9) (k : Key)
    (ho : x.regs orderReg = k.order.val) (hc : x.regs columnReg = k.column.val)
    (hr : x.regs rowReg = k.row.val) (hk : x.regs orbitReg = k.orbit.val)
    (ha : x.regs alphabetSize = letters) (hs : x.regs orbitSize = 6 ^ 24)
    (hb : x.regs tableBase = base) (hf : Fits W (base + tableLength))
    (hv : x.mem (base + k.index) = v) :
    ∃ y, ExecWithin W code x y 8 ∧ y.mem = x.mem ∧ y.regs output = v ∧
      ∀ r : Fin 9, r ≠ address → r ≠ output → y.regs r = x.regs r := by
  have hletters : 1 ≤ letters := by rw [letters_eq]; exact Fintype.card_pos
  have h₀ : Fits W k.index := hf.of_le (k.index_lt.le.trans (Nat.le_add_left ..))
  have h₁ : Fits W (k.lettersIndex * 6 ^ 24) := h₀.of_le (Nat.le_add_right ..)
  have h₂ : Fits W k.lettersIndex := h₁.of_le (Nat.le_mul_of_pos_right _ (by decide))
  have h₃ : Fits W (k.prefix * letters) := h₂.of_le (Nat.le_add_right ..)
  have h₄ : Fits W k.prefix := h₃.of_le (Nat.le_mul_of_pos_right _ hletters)
  have h₅ : Fits W (k.order.val * letters) := h₄.of_le (Nat.le_add_right ..)
  have h₆ : Fits W (base + k.index) := hf.of_le (Nat.add_le_add_left k.index_lt.le _)
  let s₁ := x.set address (k.order.val * letters)
  let s₂ := s₁.set address k.prefix
  let s₃ := s₂.set address (k.prefix * letters)
  let s₄ := s₃.set address k.lettersIndex
  let s₅ := s₄.set address (k.lettersIndex * 6 ^ 24)
  let s₆ := s₅.set address k.index
  let s₇ := s₆.set address (base + k.index)
  let y := s₇.set output v
  have e₁ : ExecWithin W (ram[address ← orderReg * alphabetSize] : Code .standard 9) x s₁ 1 :=
    arithmetic (by rw [ho, ha]; rfl) h₅
  have e₂ : ExecWithin W (ram[address ← address + columnReg] : Code .standard 9) s₁ s₂ 1 :=
    arithmetic (by simp +decide [s₁, hc, Key.prefix, BinOp.eval]) h₄
  have e₃ : ExecWithin W (ram[address ← address * alphabetSize] : Code .standard 9) s₂ s₃ 1 :=
    arithmetic (by simp +decide [s₁, s₂, ha, BinOp.eval]) h₃
  have e₄ : ExecWithin W (ram[address ← address + rowReg] : Code .standard 9) s₃ s₄ 1 :=
    arithmetic (by simp +decide [s₁, s₂, s₃, hr, Key.lettersIndex, BinOp.eval]) h₂
  have e₅ : ExecWithin W (ram[address ← address * orbitSize] : Code .standard 9) s₄ s₅ 1 :=
    arithmetic (by simp +decide [s₁, s₂, s₃, s₄, hs, BinOp.eval]) h₁
  have e₆ : ExecWithin W (ram[address ← address + orbitReg] : Code .standard 9) s₅ s₆ 1 :=
    arithmetic (by simp +decide [s₁, s₂, s₃, s₄, s₅, hk, Key.index, BinOp.eval]) h₀
  have e₇ : ExecWithin W (ram[address ← tableBase + address] : Code .standard 9) s₆ s₇ 1 :=
    arithmetic (by simp +decide [s₁, s₂, s₃, s₄, s₅, s₆, hb, BinOp.eval]) h₆
  have hy : s₇.mem (s₇.regs address) = v := by
    change x.mem (s₇.regs address) = _
    rw [show s₇.regs address = base + k.index by simp [s₇], hv]
  have e₈ : ExecWithin W (ram[output ← *address] : Code .standard 9) s₇ y 1 := by
    simpa only [y, hy] using (ExecWithin.load (w := W) (x := s₇) (d := output) (a := address) (B := .standard))
  refine ⟨y, e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq (e₆.seq (e₇.seq e₈)))))), rfl, by simp [y], ?_⟩
  intro r h₁ h₂
  simp only [y, s₇, s₆, s₅, s₄, s₃, s₂, s₁, Data.set_regs, Function.update_of_ne h₁,
    Function.update_of_ne h₂]

theorem exec_frame {W base : ℕ} (x : Data 9) (alphabet : Fin letters → EvenWires) (k : Key)
    (ho : x.regs orderReg = k.order.val) (hc : x.regs columnReg = k.column.val)
    (hr : x.regs rowReg = k.row.val) (hk : x.regs orbitReg = k.orbit.val)
    (ha : x.regs alphabetSize = letters) (hs : x.regs orbitSize = 6 ^ 24)
    (hb : x.regs tableBase = base) (hf : Fits W (base + tableLength))
    (hmem : ∀ i < tableLength, x.mem (base + i) = table alphabet i) :
    ∃ y, ExecWithin W code x y 8 ∧ y.mem = x.mem ∧ y.regs output = value alphabet k ∧
      ∀ r : Fin 9, r ≠ address → r ≠ output → y.regs r = x.regs r :=
  exec_value_frame x k ho hc hr hk ha hs hb hf ((hmem k.index k.index_lt).trans (table_index alphabet k))

theorem exec {W base : ℕ} (x : Data 9) (alphabet : Fin letters → EvenWires) (k : Key)
    (ho : x.regs orderReg = k.order.val) (hc : x.regs columnReg = k.column.val)
    (hr : x.regs rowReg = k.row.val) (hk : x.regs orbitReg = k.orbit.val)
    (ha : x.regs alphabetSize = letters) (hs : x.regs orbitSize = 6 ^ 24)
    (hb : x.regs tableBase = base) (hf : Fits W (base + tableLength))
    (hmem : ∀ i < tableLength, x.mem (base + i) = table alphabet i) :
    ∃ y, ExecWithin W code x y 8 ∧ y.mem = x.mem ∧ y.regs output = value alphabet k := by
  obtain ⟨y, he, hm, hv, _⟩ := exec_frame x alphabet k ho hc hr hk ha hs hb hf hmem
  exact ⟨y, he, hm, hv⟩

end Rubik.Cube.Slotnet61.OrbitLookup
