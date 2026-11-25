module

public import Rubik.OddHTMKernelPhaseFacts
public import Rubik.OddHTMStabilizer
import Mathlib.Tactic

/-! Offline products can certify transversals without checking closure of
the whole table. Distinct pivot images give distinct products, and the
product witnesses already establish subgroup membership. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.WordCertificate

theorem stickerAt_injective : Function.Injective stickerAt := by
  intro a b h
  apply Fin.ext
  exact referenceStickers_nodup.getElem_inj.mp h

structure GroupEntry (G : Subgroup PositionPerm) where
  position : G
  images : Images
  agrees : Matches images position.val

def GroupEntry.one (G : Subgroup PositionPerm) : GroupEntry G :=
  ⟨1, identity, identity_matches⟩

def GroupEntry.ofTurn {G : Subgroup PositionPerm} (t : Fin 18) (h : action (turnAt t) ∈ G) :
    GroupEntry G :=
  ⟨⟨action (turnAt t), h⟩, moveImages t, move_matches t⟩

def GroupEntry.product {G : Subgroup PositionPerm} (a b : GroupEntry G) (out : Images)
    (h : compose a.images b.images = out) : GroupEntry G :=
  ⟨a.position * b.position, out, product_matches a.agrees b.agrees h⟩

def GroupEntry.inverse {G : Subgroup PositionPerm} (a : GroupEntry G) (out : Images)
    (h : compose a.images out = identity) : GroupEntry G :=
  ⟨a.position⁻¹, out, inverse_matches a.agrees h⟩

structure Transversal (G : Subgroup PositionPerm) where
  pivot : Fin 54
  entries : List (GroupEntry G)

def Transversal.level {G : Subgroup PositionPerm} (row : Transversal G) : StabilizerLevel :=
  ⟨stickerAt row.pivot, row.entries.map fun entry => entry.position.val⟩

private theorem representatives_levels {G : Subgroup PositionPerm} (rows : List (Transversal G)) :
    StabilizerChain.representatives (rows.map Transversal.level) =
      (rows.flatMap Transversal.entries).map (fun r => r.position.val) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, StabilizerChain.representatives, List.flatMap_cons, List.map_append,
      Transversal.level] at ih ⊢
    rw [ih]

def checkTransversals {G : Subgroup PositionPerm} : List (Transversal G) → Bool
  | [] => true
  | row :: rest =>
    decide ((row.entries.map fun entry => entry.images[row.pivot.val]).Nodup) &&
      (rest.flatMap Transversal.entries).all (fun entry => entry.images[row.pivot.val] == row.pivot) &&
      checkTransversals rest

theorem checkTransversals_sound {G : Subgroup PositionPerm} (rows : List (Transversal G))
    (h : checkTransversals rows = true) :
    StabilizerChain.separated (rows.map Transversal.level) = true := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [checkTransversals, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hn, hf⟩, ht⟩ := h
    simp only [List.map_cons, StabilizerChain.separated, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨?_, ?_⟩, ih ht⟩
    · have hv :
        (row.level.reps.map fun p => (p row.level.pivot).val) =
          (row.entries.map fun entry => entry.images[row.pivot.val]).map
            (fun i => (stickerAt i).val) := by
        simp only [Transversal.level, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro entry _
        exact congrArg Subtype.val (entry.agrees row.pivot).symm
      rw [hv]
      exact hn.map (fun _ _ he => stickerAt_injective (Subtype.ext he))
    · intro p hp
      rw [representatives_levels] at hp
      obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hp
      have hm := entry.agrees row.pivot
      rw [beq_iff_eq.mp (hf entry he)] at hm
      exact beq_iff_eq.mpr (congrArg Subtype.val hm.symm)

theorem order_lower_of_transversals (G : Subgroup PositionPerm) [Finite G]
    (rows : List (Transversal G)) (h : checkTransversals rows = true) :
    (rows.map fun row => row.entries.length).prod ≤ Nat.card G := by
  let chain := rows.map Transversal.level
  have hg : StabilizerChain.generated chain ≤ G := by
    rw [StabilizerChain.generated, Subgroup.closure_le]
    intro p hp
    change p ∈ StabilizerChain.representatives (rows.map Transversal.level) at hp
    rw [representatives_levels] at hp
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp hp
    exact entry.position.property
  let embed (p : StabilizerChain.products chain) : G :=
    ⟨p.val, hg (StabilizerChain.products_subset_generated chain p.val p.property)⟩
  have he : Function.Injective embed := fun _ _ h =>
    Subtype.ext (congrArg (fun p : G => p.val) h)
  have hc := Nat.card_le_card_of_injective embed he
  rw [StabilizerChain.order_products chain (checkTransversals_sound rows h)] at hc
  simpa only [chain, StabilizerChain.order, List.map_map, Function.comp_def, Transversal.level,
    List.length_map] using hc

end Rubik.Cube.Odd.HTM.WordCertificate
