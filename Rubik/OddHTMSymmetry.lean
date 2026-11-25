module

public import Rubik.OddHTMCoset
public meta import Rubik.OddHTMCoset
import Mathlib.Tactic

/-! The 48 spatial symmetries preserve the half-turn move budget. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM

def mirrorFace : Face → Face
  | (.x, b) => (.x, !b)
  | (.y, b) => (.y, b)
  | (.z, b) => (.z, b)

def mirrorSlot (s : Slot 0) : Slot 0 :=
  ((reflect s.1.1, s.1.2), mirrorFace s.2)

theorem onSurface_mirror (s : Slot 0) (hs : OnSurface s) : OnSurface (mirrorSlot s) := by
  rcases s with ⟨⟨x, y, z⟩, a, b⟩
  cases a <;> simp_all [OnSurface, mirrorSlot, mirrorFace, coordinate, reflect, Cube.reflect]

theorem mirrorSlot_involution (s : Slot 0) : mirrorSlot (mirrorSlot s) = s := by
  rcases s with ⟨⟨x, y, z⟩, a, b⟩
  cases a <;> simp [mirrorSlot, mirrorFace]

def mirror : PositionPerm where
  toFun s := ⟨mirrorSlot s.val, onSurface_mirror s.val s.property⟩
  invFun s := ⟨mirrorSlot s.val, onSurface_mirror s.val s.property⟩
  left_inv s := Subtype.ext (mirrorSlot_involution s.val)
  right_inv s := Subtype.ext (mirrorSlot_involution s.val)

def symmetries : List PositionPerm :=
  let rs := orientations.map rotation
  rs ++ rs.map (fun r => r * mirror)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem symmetries_size :
    (symmetries.map stickerSignature).eraseDups.length = 48 ∧ symmetries.length = 48 := by
  decide +kernel

private theorem symmetries_length : symmetries.length = 48 := by decide

private theorem turns_length : turns.length = 18 := rfl

private def symmetryAt (i : Fin 48) : PositionPerm :=
  symmetries[i.val]'(by simpa only [symmetries_length] using i.isLt)

private def turnAt (i : Fin 18) : Turn :=
  turns[i.val]'(by simpa only [turns_length] using i.isLt)

/-- Each row records the inverse index and the indices of the 18 conjugated turns.
The turn indices occupy successive five-bit fields. -/
private def symmetryWitnesses : Vector (Fin 48 × Nat) 48 := #v[
  (0, 0x2307b9ac5a928398a418820),
  (3, 0x0c74254b8c1ee6b0a418820),
  (2, 0x18d73e1131d0952ca418820),
  (1, 0x16a4a0e6635cf844a418820),
  (6, 0x0a4188205a9283998d73e11),
  (5, 0x18d73e115a9283980110c85),
  (4, 0x00110c855a92839a307b9ac),
  (9, 0x2307b9ac004432156a4a0e6),
  (8, 0x2307b9ac31d0952c0110c85),
  (7, 0x2307b9ac29062080c74254b),
  (22, 0x0c74254b290620818d73e11),
  (11, 0x0c74254b635cf8440110c85),
  (23, 0x0c74254b00443216307b9ac),
  (21, 0x0a4188208c1ee6b16a4a0e6),
  (14, 0x16a4a0e68c1ee6b00110c85),
  (20, 0x00110c858c1ee6b0c74254b),
  (16, 0x00110c8531d0952d8d73e11),
  (17, 0x0a41882031d0952e307b9ac),
  (18, 0x18d73e11290620816a4a0e6),
  (19, 0x18d73e1100443214c74254b),
  (15, 0x16a4a0e6004432158d73e11),
  (13, 0x16a4a0e629062082307b9ac),
  (10, 0x00110c85635cf8456a4a0e6),
  (12, 0x0a418820635cf844c74254b),
  (24, 0x1f08b1ae4a9663a04101483),
  (27, 0x10732d497c22c6b84101483),
  (26, 0x1cd6460f41ccb5244101483),
  (25, 0x12a598e87359183c4101483),
  (28, 0x064280224a9663a1f08b1ae),
  (29, 0x1cd6460f4a9663a06428022),
  (30, 0x041014834a9663a1cd6460f),
  (31, 0x1f08b1ae1040520d0732d49),
  (32, 0x1f08b1ae41ccb5246428022),
  (33, 0x1f08b1ae190a00892a598e8),
  (47, 0x10732d49190a0089f08b1ae),
  (35, 0x10732d497359183c6428022),
  (46, 0x10732d491040520dcd6460f),
  (44, 0x064280227c22c6b90732d49),
  (38, 0x12a598e87c22c6b86428022),
  (45, 0x041014837c22c6b92a598e8),
  (41, 0x0410148341ccb525f08b1ae),
  (40, 0x0642802241ccb525cd6460f),
  (43, 0x1cd6460f190a00890732d49),
  (42, 0x1cd6460f1040520d2a598e8),
  (37, 0x12a598e81040520df08b1ae),
  (39, 0x12a598e8190a0089cd6460f),
  (36, 0x041014837359183d0732d49),
  (34, 0x064280227359183d2a598e8)
]

private def inverseWitness (i : Fin 48) : PositionPerm :=
  symmetryAt symmetryWitnesses[i.val].1

private def conjugateWitness (i : Fin 48) (j : Fin 18) : Turn :=
  turnAt (Fin.ofNat 18 ((symmetryWitnesses[i.val].2 >>> (5 * j.val)) % 32))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem inverseWitness_sound (i : Fin 48) :
    (stickerSignature (inverseWitness i) == stickerSignature (symmetryAt i)⁻¹) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem conjugateWitness_sound (i : Fin 48) :
    ((List.finRange 18).all fun j =>
      stickerSignature (action (conjugateWitness i j)) ==
        stickerSignature (symmetryAt i * action (turnAt j) * (symmetryAt i)⁻¹)) = true := by
  fin_cases i <;> decide +kernel

theorem symmetries_inv {s : PositionPerm} (hs : s ∈ symmetries) : s⁻¹ ∈ symmetries := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  let j : Fin 48 := ⟨i, symmetries_length ▸ hi⟩
  change (symmetryAt j)⁻¹ ∈ symmetries
  rw [← stickerSignature_inj (beq_iff_eq.mp (inverseWitness_sound j))]
  exact List.getElem_mem _

theorem action_conjugate {s : PositionPerm} (hs : s ∈ symmetries) (t : Turn) :
    ∃ u : Turn, action u = s * action t * s⁻¹ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (mem_turns t)
  let a : Fin 48 := ⟨i, symmetries_length ▸ hi⟩
  let b : Fin 18 := ⟨j, turns_length ▸ hj⟩
  exact ⟨conjugateWitness a b, stickerSignature_inj
    (beq_iff_eq.mp (List.all_eq_true.mp (conjugateWitness_sound a) b (List.mem_finRange b)))⟩

theorem word_conjugate {s : PositionPerm} (hs : s ∈ symmetries) (w : List Turn) :
    ∃ v : List Turn, v.length = w.length ∧ eval action v = s * eval action w * s⁻¹ := by
  induction w with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons t w ih =>
    obtain ⟨v, hv, he⟩ := ih
    obtain ⟨u, hu⟩ := action_conjugate hs t
    refine ⟨u :: v, congrArg Nat.succ hv, ?_⟩
    rw [eval_cons, eval_cons, he, hu]
    group

theorem solvedBy_conjugate {s p : PositionPerm} {k : ℕ}
    (hs : s ∈ symmetries) (hp : SolvedBy k p) : SolvedBy k (s * p * s⁻¹) := by
  obtain ⟨w, hl, he⟩ := hp
  obtain ⟨v, hv, hv'⟩ := word_conjugate hs w
  refine ⟨v, hv ▸ hl, ?_⟩
  rw [hv', show s * eval action w * s⁻¹ * (s * p * s⁻¹) =
    s * (eval action w * p) * s⁻¹ by group, he]
  simp

theorem inverseTurn_action (t : Turn) : action (inverseTurn t) = (action t)⁻¹ := by
  rcases t with ⟨⟨a, side⟩, θ⟩
  have h : turn (inverseTurn ((a, side), θ)) = Odd.inverse (turn ((a, side), θ)) := by
    cases θ <;> rfl
  unfold action
  rw [h, Odd.inverse_perm]

theorem solvedBy_inverse {p : PositionPerm} {k : ℕ} (hp : SolvedBy k p) :
    SolvedBy k p⁻¹ := by
  obtain ⟨w, hl, h⟩ := hp
  refine ⟨undo inverseTurn w, by simpa using hl, ?_⟩
  rw [eval_undo action inverseTurn inverseTurn_action]
  have e : eval action w = p⁻¹ := by
    have he := congrArg (fun x : PositionPerm => x * p⁻¹) h
    simpa [mul_assoc] using he
  rw [e, inv_mul_cancel]

/-- The final covering check needs a hit for one reorientation of each
reachable position, with the hit expressed in the chosen coset's coordinates. -/
theorem outerDiameter_of_symmetric_hits {k : ℕ}
    (h : ∀ w : List Turn, ∃ s ∈ symmetries, ∃ p : PositionPerm,
      CosetHit p k ((s⁻¹ * eval action w * s)⁻¹ * p)) :
    OuterDiameterLE k := by
  apply outerDiameter_of_word_bound
  intro w
  obtain ⟨s, hs, p, hhit⟩ := h w
  have he : p * ((s⁻¹ * eval action w * s)⁻¹ * p)⁻¹ = s⁻¹ * eval action w * s := by group
  have hp : SolvedBy k (s⁻¹ * eval action w * s) := he ▸ hhit.2
  have ht := solvedBy_conjugate hs hp
  rwa [show s * (s⁻¹ * eval action w * s) * s⁻¹ = eval action w by group] at ht

end Rubik.Cube.Odd.HTM
