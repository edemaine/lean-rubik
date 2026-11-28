module

public import Rubik.OddHTMDiameterOrbitBeltWitness
import Rubik.OddHTMDiameterOrbitBeltPart0
import Rubik.OddHTMDiameterOrbitBeltPart1
import Rubik.OddHTMDiameterOrbitBeltPart2
import Rubik.OddHTMDiameterOrbitBeltPart3
import Rubik.OddHTMDiameterOrbitBeltPart4
import Rubik.OddHTMDiameterOrbitBeltPart5
import Rubik.OddHTMDiameterOrbitBeltPart6
import Rubik.OddHTMDiameterOrbitBeltPart7
import Mathlib.Tactic

/-! A direct certificate handles the positions for which all three belts
have exceptional four-edge projections. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterOrbit.Belts

open WordCertificate

private theorem firstBatch (b : Fin 8) (i : Fin 16) :
    checkFirst ⟨(16 * b.val + i.val) % 124, Nat.mod_lt _ (by decide)⟩ = true := by
  fin_cases b
  · exact checkedFirst0 i
  · exact checkedFirst1 i
  · exact checkedFirst2 i
  · exact checkedFirst3 i
  · exact checkedFirst4 i
  · exact checkedFirst5 i
  · exact checkedFirst6 i
  · exact checkedFirst7 i

private theorem firstChecked (i : ExceptionalIndex) : checkFirst i = true := by
  let b : Fin 8 := ⟨i.val / 16, by have := i.isLt; omega⟩
  let k := Fin.ofNat 16 i.val
  have h : 16 * b.val + k.val = i.val := Nat.div_add_mod _ _
  have hi : (⟨(16 * b.val + k.val) % 124, Nat.mod_lt _ (by decide)⟩ : ExceptionalIndex) = i :=
    Fin.ext (by change (16 * b.val + k.val) % 124 = i.val; rw [h, Nat.mod_eq_of_lt i.isLt])
  exact hi ▸ firstBatch b k

private theorem witnessBatch (b : Fin 8) (i : Fin 48) :
    checkWitness ⟨48 * b.val + i.val, by have := b.isLt; have := i.isLt; omega⟩ = true := by
  fin_cases b
  · exact checkedWitness0 i
  · exact checkedWitness1 i
  · exact checkedWitness2 i
  · exact checkedWitness3 i
  · exact checkedWitness4 i
  · exact checkedWitness5 i
  · exact checkedWitness6 i
  · exact checkedWitness7 i

private theorem witnessChecked (i : CertificateIndex) : checkWitness i = true := by
  let b : Fin 8 := ⟨i.val / 48, by have := i.isLt; omega⟩
  let k := Fin.ofNat 48 i.val
  have h : 48 * b.val + k.val = i.val := Nat.div_add_mod _ _
  have hlt : 48 * b.val + k.val < 384 := h.symm ▸ i.isLt
  have hi : (⟨48 * b.val + k.val, hlt⟩ : CertificateIndex) = i := Fin.ext h
  exact hi ▸ witnessBatch b k

set_option maxHeartbeats 2000000 in
theorem solve_of_exceptions {p : PositionPerm} (hp : p ∈ cubeGroup) (model : CubieModel p)
    (hc : ∀ i ∈ cornerMarks, p (stickerAt i) = stickerAt i)
    (d : Fin 3 → ExceptionalIndex) (h : ∀ b, Hits (reorient b p) (d b)) : SolvedBy 23 p := by
  let weight (b : Fin 3) := ∑ k : Fin 4, (2 : Nat) ^ (model.edge.piece (beltPiece b k)).val
  let twist (b : Fin 3) := ∑ k : Fin 4, model.edge.flip (beltPiece b k)
  have himage (b : Fin 3) (k : Fin 4) :
      (model.edge.piece (beltPiece b k), model.edge.flip (beltPiece b k)) =
        projectedEdge b (d b) k := by
    simpa only [EdgeAction.onSticker, zero_add] using image_of_hits model (h b) k
  have hkey (b : Fin 3) : key b (d b) = 2 * weight b + (twist b).val := by
    rw [key_matches]
    simp only [← himage, weight, twist]
  have htwist (b : Fin 3) : (twist b).val < 2 := ZMod.val_lt _
  have hw : weight 0 + weight 1 + weight 2 = 4095 := by
    calc
      _ = ∑ b : Fin 3, weight b := by rw [Fin.sum_univ_three, add_assoc]
      _ = ∑ e : EdgeIndex, (2 : Nat) ^ (model.edge.piece e).val :=
        sum_belts (fun e => (2 : Nat) ^ (model.edge.piece e).val)
      _ = ∑ e : EdgeIndex, (2 : Nat) ^ e.val :=
        Equiv.sum_comp model.edge.piece (fun e => (2 : Nat) ^ e.val)
      _ = 4095 := by decide +kernel
  have hf : twist 0 + twist 1 + twist 2 = 0 := by
    calc
      _ = ∑ b : Fin 3, twist b := by rw [Fin.sum_univ_three, add_assoc]
      _ = ∑ e : EdgeIndex, model.edge.flip e := sum_belts model.edge.flip
      _ = 0 := model.edge.even
  have hflip := congrArg ZMod.val hf
  simp only [ZMod.val_add, ZMod.val_zero] at hflip
  obtain ⟨t, h0, h1, h2⟩ := certificate_of_keys (j := d 1) (k := d 2) (firstChecked (d 0))
    (by rw [hkey, hkey, hkey]; have := htwist 0; have := htwist 1; have := htwist 2; omega)
    (by rw [hkey, hkey, hkey]; omega)
  have hproj (b : Fin 3) : certProjection b t = d b := by
    fin_cases b
    · exact h0
    · exact h1
    · exact h2
  apply solve_of_witness hp model (witnessChecked t) hc
  intro e
  rw [expectedImage, hproj, ← image_of_hits model (h (beltOf e).1), beltOf_piece]

end Rubik.Cube.Odd.HTM.DiameterOrbit.Belts
