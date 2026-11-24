module

public import Rubik.CornerModel
import Mathlib.Tactic

/-! Recorded 24-wire actions for the eighteen corner turns. -/

@[expose] public section

namespace Rubik.Cube

def cornerMoves : List (Move 0) := do
  let axis ← [Axis.x, Axis.y, Axis.z]
  let side ← [false, true]
  let angle ← [Angle.positive, Angle.half, Angle.negative]
  [(axis, (0, side), angle)]

theorem cornerMoves_mem (t : Move 0) : t ∈ cornerMoves := by
  rcases t with ⟨a, ⟨d, s⟩, angle⟩
  have hd : d = 0 := Fin.ext (by
    have := d.isLt
    change d.val < 1 at this
    change d.val = 0
    omega)
  subst d
  cases a <;> cases s <;> cases angle <;> decide

theorem cornerMoves_length : cornerMoves.length = 18 := by decide +kernel

def cornerMoveAt (i : Fin 18) : Move 0 :=
  cornerMoves[i.val]'(cornerMoves_length.symm ▸ i.isLt)

theorem cornerMoveAt_surjective : Function.Surjective cornerMoveAt := by
  intro t
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (cornerMoves_mem t)
  exact ⟨⟨i, cornerMoves_length ▸ hi⟩, he⟩

/-- Each move occupies one row of 24 five-bit wire images. -/
def cornerMoveCodes : Vector Nat 18 := #v[
  0xbdab49ca307b9ac1948a4ac2011907,
  0xbdab49ca307b9ac1040520d0732d49,
  0xbdab49ca307b9ac320e10094958ca4,
  0x83e35bd98e6ce545a928398a418820,
  0x7359183e9395ed55a928398a418820,
  0x9ca8c736b7b41f15a928398a418820,
  0xbdab49c9cd608205a92839a3079483,
  0xbdab49c841014835a928399cd6460f,
  0xbdab49c8a41c60f5a92839841039ac,
  0xa4e4839a307b9acbdaab524a418820,
  0x41ccb526307b9aca4e57b54a418820,
  0x5a937b56307b9ac41cd49c8a418820,
  0xbdaa7322307ca935a920104a41b58e,
  0xbdaa2082307a0e65a92e6b0a41d272,
  0xbdaad63a30780415a932a4ca419cc8,
  0x4ad549cad5bb9ac20ca8399f180820,
  0x290749c96a4b9ac8c1e839af6a8820,
  0x7c6149c8832b9acb56e83992b50820
]

def packedCornerMove (t : Fin 18) (i : Fin 24) : Fin 24 :=
  Fin.ofNat 24 (cornerMoveCodes[t.val] / 32 ^ i.val % 32)

set_option maxRecDepth 8192 in
theorem packedCornerMove_eq (t : Fin 18) (i : Fin 24) :
    packedCornerMove t i = cornerTurn (cornerMoveAt t) i := by
  have check (u : Fin 18) : (List.finRange 24).all (fun j =>
      packedCornerMove u j == cornerTurn (cornerMoveAt u) j) = true := by
    fin_cases u <;> decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp (check t) i (List.mem_finRange i))

def decodeCornerWord : Nat → Nat → List (Move 0)
  | 0, _ => []
  | n + 1, code => cornerMoveAt (Fin.ofNat 18 (code % 32)) :: decodeCornerWord n (code / 32)

theorem decodeCornerWord_length (n code : Nat) : (decodeCornerWord n code).length = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => simp only [decodeCornerWord, List.length_cons, ih]

def applyPackedCornerWord : Nat → Nat → Fin 24 → Fin 24
  | 0, _, i => i
  | n + 1, code, i =>
    applyPackedCornerWord n (code / 32) (packedCornerMove (Fin.ofNat 18 (code % 32)) i)

theorem applyPackedCornerWord_eq (n code : Nat) (i : Fin 24) :
    applyPackedCornerWord n code i = eval cornerTurn (decodeCornerWord n code) i := by
  induction n generalizing i code with
  | zero => rfl
  | succ n ih =>
    simp only [applyPackedCornerWord, decodeCornerWord, eval_cons, Equiv.Perm.mul_apply, ih,
      packedCornerMove_eq]

end Rubik.Cube
