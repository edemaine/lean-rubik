module

public import Rubik.OddHTMSuperflip
public import Rubik.OddHTMWordCertificate
public import Rubik.OddHTMProjectedTriplesData
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! Check an offline reachability table for projections to three edge stickers. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.EdgeEleven

open WordCertificate Network

structure Triple where
  first : Fin 24
  second : Fin 24
  third : Fin 24
  first_lt : first < second
  second_lt : second < third

abbrev DistinctTriple (a b c : Fin 24) := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Triple.sorted (a b c : Fin 24) (h : DistinctTriple a b c) : Triple :=
  if hab : a < b then
    if hbc : b < c then ⟨a,b,c,hab,hbc⟩
    else if hac : a < c then ⟨a,c,b,hac,lt_of_le_of_ne (le_of_not_gt hbc) h.2.2.symm⟩
    else ⟨c,a,b,lt_of_le_of_ne (le_of_not_gt hac) h.2.1.symm,hab⟩
  else
    have hba := lt_of_le_of_ne (le_of_not_gt hab) h.1.symm
    if hac : a < c then ⟨b,a,c,hba,hac⟩
    else if hbc : b < c then ⟨b,c,a,hbc,lt_of_le_of_ne (le_of_not_gt hac) h.2.1.symm⟩
    else ⟨c,b,a,lt_of_le_of_ne (le_of_not_gt hbc) h.2.2.symm,hba⟩

def Triple.members (s : Triple) : Finset (Fin 24) := {s.first, s.second, s.third}

theorem Triple.sorted_members (a b c : Fin 24) (h : DistinctTriple a b c) :
    (Triple.sorted a b c h).members = {a,b,c} := by
  ext i
  by_cases hab : a < b <;> by_cases hbc : b < c <;> by_cases hac : a < c <;>
    simp only [Triple.sorted, hab, hbc, hac, dite_true, dite_false, Triple.members,
      Finset.mem_insert, Finset.mem_singleton] <;> aesop

theorem Triple.members_injective : Function.Injective Triple.members := by
  rintro ⟨a,b,c,hab,hbc⟩ ⟨x,y,z,hxy,hyz⟩ h
  change ({a,b,c} : Finset (Fin 24)) = {x,y,z} at h
  have ax : a ≤ x := by
    have hx : x ∈ ({a,b,c} : Finset (Fin 24)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have xa : x ≤ a := by
    have ha : a ∈ ({x,y,z} : Finset (Fin 24)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  have hax := le_antisymm ax xa
  subst x
  have bz : c ≤ z := by
    have hc : c ∈ ({a,y,z} : Finset (Fin 24)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> omega
  have zb : z ≤ c := by
    have hz : z ∈ ({a,b,c} : Finset (Fin 24)) := by rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  have hcz := le_antisymm bz zb
  subst z
  have hb : b ∈ ({a,y,c} : Finset (Fin 24)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl <;> first | rfl | omega

def Triple.rank (s : Triple) : Nat :=
  s.third.val.choose 3 + s.second.val.choose 2 + s.first.val

private theorem Triple.rank_lt (s : Triple) : s.rank < 2048 := by
  have h₂ := s.second_lt
  have h₃ := s.third.isLt
  have ha := s.first_lt
  have hbb : s.second.val ≤ 22 := by omega
  have haa : s.first.val ≤ 21 := by omega
  have hcc : s.third.val ≤ 23 := by omega
  unfold Triple.rank
  calc
    _ ≤ (23 : Nat).choose 3 + (22 : Nat).choose 2 + 21 :=
      Nat.add_le_add (Nat.add_le_add (Nat.choose_le_choose 3 hcc) (Nat.choose_le_choose 2 hbb)) haa
    _ < _ := by decide +kernel

def markerEquiv : EdgeSticker ≃ Fin 24 := finProdFinEquiv

def packedEdgeAt (t : Fin 18) (i : Fin 24) : Fin 24 :=
  Fin.ofNat 24 ((edgeMoveBits[t.val] >>> (5 * i.val)) % 32)

private def packedEdgeCheck (t : Fin 18) : Bool :=
  (List.finRange 24).all fun i =>
    packedEdgeAt t i == markerEquiv ((generatorEdgeAction (turnAt t)).onSticker (markerEquiv.symm i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem packedEdgeCheck_true (t : Fin 18) : packedEdgeCheck t = true := by
  fin_cases t <;> decide +kernel

theorem packedEdgeAt_eq (t : Fin 18) (i : Fin 24) :
    packedEdgeAt t i = markerEquiv ((generatorEdgeAction (turnAt t)).onSticker (markerEquiv.symm i)) :=
  beq_iff_eq.mp (List.all_eq_true.mp (packedEdgeCheck_true t) i (List.mem_finRange i))

theorem onSticker_injective (a : EdgeAction) : Function.Injective a.onSticker := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hp : i = j := a.piece.injective (congrArg Prod.fst h)
  subst j
  exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h))

theorem packedEdgeAt_injective (t : Fin 18) : Function.Injective (packedEdgeAt t) := by
  intro i j h
  rw [packedEdgeAt_eq, packedEdgeAt_eq] at h
  exact markerEquiv.symm.injective (onSticker_injective _ (markerEquiv.injective h))

def Triple.map (f : Fin 24 → Fin 24) (hf : Function.Injective f) (s : Triple) : Triple :=
  Triple.sorted (f s.first) (f s.second) (f s.third)
    ⟨hf.ne s.first_lt.ne, hf.ne (s.first_lt.trans s.second_lt).ne, hf.ne s.second_lt.ne⟩

theorem Triple.map_members (f : Fin 24 → Fin 24) (hf : Function.Injective f) (s : Triple) :
    (s.map f hf).members = s.members.image f := by
  rw [Triple.map, Triple.sorted_members]
  simp only [Triple.members, Finset.image_insert, Finset.image_singleton]

def tripleStep (t : Fin 18) (s : Triple) : Triple := s.map (packedEdgeAt t) (packedEdgeAt_injective t)

def checkTripleRoute (t : Fin 18) (k : Fin 24) : Bool :=
  let stages := tripleRoutes[t.val]
  (List.finRange k.val).all fun j =>
    (List.finRange j.val).all fun i =>
      let s : Triple :=
        ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, k, i.isLt, j.isLt⟩
      routeIndex stages s.rank == (tripleStep t s).rank

private def checkedStage (t : Fin 18) : Bool :=
  tripleRoutes[t.val].all (fun s => s.valid && decide ((s.lower <<< s.distance) < 2 ^ 2048))

set_option maxRecDepth 8192 in
private theorem checkedStage_true (t : Fin 18) : checkedStage t = true := by
  fin_cases t <;> decide +kernel

private theorem tripleRoute_sound (t : Fin 18) (s : Triple)
    (hc : ∀ k, checkTripleRoute t k = true) :
    routeIndex tripleRoutes[t.val] s.rank = (tripleStep t s).rank := by
  let j : Fin s.third.val := ⟨s.second.val, s.second_lt⟩
  let i : Fin j.val := ⟨s.first.val, s.first_lt⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (hc s.third) j (List.mem_finRange j)) i (List.mem_finRange i))

def RouteWidth : Nat := 2048

def pullPacket (t : Fin 18) (packet : Nat) : Nat :=
  applyRowsRoute RouteWidth 8 tripleRoutes[t.val] packet

private theorem pullPacket_testBit (t : Fin 18) (s : Triple) (i : Fin 8) (bits : Nat)
    (hc : ∀ k, checkTripleRoute t k = true) :
    (pullPacket t bits).testBit (RouteWidth * i.val + s.rank) =
      bits.testBit (RouteWidth * i.val + (tripleStep t s).rank) := by
  have hs (q : BitRouteStage) (hq : q ∈ tripleRoutes[t.val]) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checkedStage_true t) q hq)
  rw [pullPacket, RouteWidth, applyRowsRoute_testBit _ _ _ (fun p hp => (hs p hp).1)
      (fun p hp => of_decide_eq_true (hs p hp).2) _ _ _ i.isLt s.rank_lt,
    tripleRoute_sound t s hc]

def turnType (t : Fin 18) : Fin 4 :=
  if t.val % 3 = 1 then 3 else Fin.ofNat 4 (t.val / 6)

def capacity (a : Fin 4) : Nat := (![4, 3, 3, 1] : Fin 4 → Nat) a
def stride (a : Fin 4) : Nat := (![1, 5, 20, 80] : Fin 4 → Nat) a

def countTurns (w : List (Fin 18)) (a : Fin 4) : Nat :=
  w.countP fun t => turnType t == a

def Fits (w : List (Fin 18)) : Prop := ∀ a, countTurns w a ≤ capacity a

def budgetCode (f : Fin 4 → Nat) : Nat := f 0 + 5 * f 1 + 20 * f 2 + 80 * f 3

theorem budgetCode_lt {f : Fin 4 → Nat} (h : ∀ a, f a ≤ capacity a) :
    budgetCode f < 160 := by
  have h0 : f 0 ≤ 4 := h 0
  have h1 : f 1 ≤ 3 := h 1
  have h2 : f 2 ≤ 3 := h 2
  have h3 : f 3 ≤ 1 := h 3
  unfold budgetCode
  omega

def budget (w : List (Fin 18)) (h : Fits w) : Fin 160 :=
  ⟨budgetCode (countTurns w), budgetCode_lt h⟩

def budgetCount (b : Fin 160) (a : Fin 4) : Nat :=
  b.val / stride a % (capacity a + 1)

theorem budgetCount_eq (w : List (Fin 18)) (h : Fits w) (a : Fin 4) :
    budgetCount (budget w h) a = countTurns w a := by
  have h0 : countTurns w 0 ≤ 4 := h 0
  have h1 : countTurns w 1 ≤ 3 := h 1
  have h2 : countTurns w 2 ≤ 3 := h 2
  have h3 : countTurns w 3 ≤ 1 := h 3
  fin_cases a <;> simp [budgetCount, budget, budgetCode, stride, capacity] <;> omega

theorem countTurns_cons (t : Fin 18) (w : List (Fin 18)) (a : Fin 4) :
    countTurns (t :: w) a = countTurns w a + if turnType t = a then 1 else 0 := by
  simp only [countTurns, List.countP_cons, beq_iff_eq]

theorem tail_fits {t : Fin 18} {w : List (Fin 18)} (h : Fits (t :: w)) : Fits w := by
  intro a
  have ha := h a
  rw [countTurns_cons] at ha
  exact Nat.le_trans (Nat.le_add_right _ _) ha

def budgetSize (b : Fin 160) : Nat :=
  budgetCount b 0 + budgetCount b 1 + budgetCount b 2 + budgetCount b 3

theorem countTurns_length (w : List (Fin 18)) :
    countTurns w 0 + countTurns w 1 + countTurns w 2 + countTurns w 3 = w.length := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [countTurns_cons, List.length_cons]
    generalize he : turnType t = a
    fin_cases a <;> simp <;> omega

theorem budgetSize_eq (w : List (Fin 18)) (h : Fits w) :
    budgetSize (budget w h) = w.length := by
  simp only [budgetSize, budgetCount_eq, countTurns_length]

def previousBudget (b : Fin 160) (a : Fin 4) : Fin 160 :=
  ⟨b.val - stride a, (Nat.sub_le _ _).trans_lt b.isLt⟩

theorem budget_cons (t : Fin 18) (w : List (Fin 18)) (h : Fits (t :: w)) :
    (budget (t :: w) h).val = (budget w (tail_fits h)).val + stride (turnType t) := by
  generalize he : turnType t = a
  fin_cases a <;> simp [budget, budgetCode, stride, countTurns_cons, he] <;> omega

theorem previousBudget_eq (t : Fin 18) (w : List (Fin 18)) (h : Fits (t :: w)) :
    previousBudget (budget (t :: w) h) (turnType t) = budget w (tail_fits h) := by
  apply Fin.ext
  simp only [previousBudget, budget_cons, Nat.add_sub_cancel]

theorem budget_cons_pos (t : Fin 18) (w : List (Fin 18)) (h : Fits (t :: w)) :
    0 < budgetCount (budget (t :: w) h) (turnType t) := by
  rw [budgetCount_eq, countTurns_cons, ite_eq_left rfl]
  omega

def storedPacket (g : Fin 4) (b : Fin 160) : Nat :=
  triplePackets[g.val][b.val]

def checkBudgetStep (g : Fin 4) (b : Fin 160) : Bool :=
  if b.val = 0 then true else
    let pulled := (List.finRange 18).foldl (fun acc t =>
      if 0 < budgetCount b (turnType t) then
        acc ||| pullPacket t (storedPacket g (previousBudget b (turnType t)))
      else acc) 0
    pulled == storedPacket g b

def checkSmallBudget (g : Fin 4) (b : Fin 160) : Bool :=
  if budgetSize b ≤ 7 then checkBudgetStep g b else true

private theorem foldl_bit_included {A : Type*} (xs : List A) (f : A → Nat)
    (acc k : Nat) {x : A} (hx : x ∈ xs) (hb : (f x).testBit k = true) :
    ((xs.foldl (fun data a => data ||| f a) acc).testBit k = true) := by
  have h (ys : List A) (n : Nat) (hn : n.testBit k = true) :
      ((ys.foldl (fun data a => data ||| f a) n).testBit k = true) := by
    induction ys generalizing n with
    | nil => exact hn
    | cons a ys ih =>
      exact ih _ (by simp [Nat.testBit_or, hn])
  induction xs generalizing acc with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact h _ _ (by simp [Nat.testBit_or, hb])
    · exact ih _ ht

private theorem budgetStep_sound (g : Fin 4) (i : Fin 8) (t : Fin 18) (w : List (Fin 18))
    (s : Triple) (h : Fits (t :: w))
    (hcheck : checkBudgetStep g (budget (t :: w) h) = true)
    (hc : ∀ k, checkTripleRoute t k = true)
    (hprev : (storedPacket g (budget w (tail_fits h))).testBit
      (RouteWidth * i.val + (tripleStep t s).rank) = true) :
    (storedPacket g (budget (t :: w) h)).testBit (RouteWidth * i.val + s.rank) = true := by
  let b := budget (t :: w) h
  let f := fun r => if 0 < budgetCount b (turnType r) then
    pullPacket r (storedPacket g (previousBudget b (turnType r))) else 0
  have hb : b.val ≠ 0 := by
    have hstride : 0 < stride (turnType t) := by
      have ht : ∀ a, 0 < stride a := by intro a; fin_cases a <;> decide
      exact ht _
    have he := budget_cons t w h
    omega
  have he : (List.finRange 18).foldl (fun acc t => acc ||| f t) 0 = storedPacket g b := by
    apply beq_iff_eq.mp
    simpa only [checkBudgetStep, b, hb, ite_false, f, Nat.or_zero, apply_ite] using hcheck
  have hf : (f t).testBit (RouteWidth * i.val + s.rank) = true := by
    dsimp only [f]
    rw [ite_eq_left (budget_cons_pos t w h), previousBudget_eq, pullPacket_testBit t s i _ hc]
    exact hprev
  rw [← he]
  exact foldl_bit_included _ f _ _ (List.mem_finRange t) hf

def goodTripleIndices (indices : Nat × Nat × Nat) : Prop :=
  indices.1 < indices.2.1 ∧ indices.2.1 < indices.2.2 ∧ indices.2.2 < 12

private instance (indices : Nat × Nat × Nat) : Decidable (goodTripleIndices indices) := by
  unfold goodTripleIndices
  infer_instance

theorem selectedTriples_valid (g : Fin 4) (i : Fin 8) :
    goodTripleIndices selectedTriples[g.val][i.val] := by
  fin_cases g <;> fin_cases i <;> decide +kernel

def selectedTriple (g : Fin 4) (i : Fin 8) (flip : Bool) : Triple :=
  let choice := selectedTriples[g.val][i.val]
  let a := choice.1
  let b := choice.2.1
  let c := choice.2.2
  have h : a < b ∧ b < c ∧ c < 12 := selectedTriples_valid g i
  have f : flip.toNat < 2 := by cases flip <;> decide
  ⟨⟨2*a + flip.toNat, by omega⟩, ⟨2*b + flip.toNat, by omega⟩, ⟨2*c + flip.toNat, by omega⟩,
    by change 2*a + flip.toNat < 2*b + flip.toNat; omega,
    by change 2*b + flip.toNat < 2*c + flip.toNat; omega⟩

set_option maxRecDepth 8192 in
private theorem targetBit_true (g : Fin 4) (i : Fin 8) :
    (storedPacket g 0).testBit (RouteWidth * i.val + (selectedTriple g i true).rank) = true := by
  fin_cases g <;> fin_cases i <;> decide +kernel

def applyTripleWord : List (Fin 18) → Triple → Triple
  | [], s => s
  | t :: w, s => applyTripleWord w (tripleStep t s)

theorem applyTripleWord_append (u v : List (Fin 18)) (s : Triple) :
    applyTripleWord (u ++ v) s = applyTripleWord v (applyTripleWord u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons t u ih => exact ih (tripleStep t s)

theorem applyTripleWord_mem_packet (g : Fin 4) (i : Fin 8) (w : List (Fin 18))
    (s : Triple) (h : Fits w)
    (hroute : ∀ t k, checkTripleRoute t k = true) (hcheck : ∀ b, checkSmallBudget g b = true)
    (hlen : w.length ≤ 7) (hf : applyTripleWord w s = selectedTriple g i true) :
    (storedPacket g (budget w h)).testBit (RouteWidth * i.val + s.rank) = true := by
  induction w generalizing s with
  | nil =>
    change s = selectedTriple g i true at hf
    subst s
    exact targetBit_true g i
  | cons t w ih =>
    have hfull := hcheck (budget (t :: w) h)
    rw [checkSmallBudget, ite_eq_left (by simpa only [budgetSize_eq] using hlen)] at hfull
    exact budgetStep_sound g i t w s h hfull (hroute t) (ih _ _ (by simpa using Nat.le_of_succ_le hlen) hf)

def applyEdgeWord : List (Fin 18) → Fin 24 → Fin 24
  | [], i => i
  | t :: w, i => applyEdgeWord w (packedEdgeAt t i)

theorem applyEdgeWord_agrees (w : List (Fin 18)) (e : EdgeSticker) :
    edgeSticker (markerEquiv.symm (applyEdgeWord w (markerEquiv e))) =
      eval action (w.map turnAt) (edgeSticker e) := by
  induction w generalizing e with
  | nil => simp [applyEdgeWord, eval_nil]
  | cons t w ih =>
    simp only [applyEdgeWord, List.map_cons, eval_cons, Equiv.Perm.mul_apply, packedEdgeAt_eq,
      Equiv.symm_apply_apply, ih]
    exact congrArg (fun s : Sticker 0 => eval action (w.map turnAt) s)
      (verifiedEdgeAction_apply _ (List.all_eq_true.mp generatorCheck_correct _ (mem_turns _)) e)

theorem applyTripleWord_members (w : List (Fin 18)) (s : Triple) :
    (applyTripleWord w s).members = s.members.image (applyEdgeWord w) := by
  induction w generalizing s with
  | nil => simp [applyTripleWord, applyEdgeWord, Finset.image_id']
  | cons t w ih =>
    rw [applyTripleWord, ih, tripleStep, Triple.map_members, Finset.image_image]
    rfl

end Rubik.Cube.Odd.HTM.EdgeEleven
