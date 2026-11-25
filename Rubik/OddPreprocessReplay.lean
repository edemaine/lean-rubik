module

public import Rubik.OddPreprocessProjection
public import Rubik.OddPreprocessTable
public import Rubik.CenterReplayPass
import Mathlib.Tactic

/-! Replay the ordinary effects of the selected odd packets using the
same center-memory pass as the even solver. -/

@[expose] public section

namespace Rubik.Cube.Odd.PreprocessReplay

open Cslib.WordRAM

theorem projectWord_length_le {m : Nat} (w : List (Move m)) :
    (w.flatMap projectMove).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨a, _ | c, θ⟩
    · simpa [projectMove] using ih.trans (Nat.le_succ _)
    · simpa [projectMove, Nat.add_comm] using Nat.succ_le_succ ih

def wordID (words : List (List (Cube.Move 1))) (word : List (Cube.Move 1)) : Nat :=
  (words.findFinIdx? (· == word)).map (fun i => i.val + 1) |>.getD 0

theorem wordID_spec {words : List (List (Cube.Move 1))} {word : List (Cube.Move 1)}
    (h : word ∈ words) :
    0 < wordID words word ∧ wordID words word ≤ words.length ∧
      words[wordID words word - 1]?.getD [] = word := by
  unfold wordID
  generalize he : words.findFinIdx? (· == word) = o
  cases o with
  | none => exact ((List.findFinIdx?_eq_none_iff.mp he) word h (beq_iff_eq.mpr rfl)).elim
  | some i =>
    have eq := beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp he).1
    simp only [Option.map_some, Option.getD_some, Nat.add_sub_cancel,
      List.getElem?_eq_getElem i.isLt]
    exact ⟨Nat.succ_pos _, i.isLt, eq⟩

def evenCommonID (bound i : Nat) : Nat :=
  wordID (Cube.PreprocessTable.prefixes bound)
    ((PreprocessTable.commonPacket bound i).flatMap projectMove) - 1

def evenLocalID (bound i : Nat) : Nat :=
  wordID (Cube.referenceWords bound) ((PreprocessTable.localPacket bound i).flatMap projectMove)

theorem evenCommonID_spec {bound i : Nat} (hi : i < (PreprocessTable.commonWords bound).length) :
    evenCommonID bound i < (Cube.PreprocessTable.prefixes bound).length ∧
      Cube.PreprocessTable.outerPacket bound (evenCommonID bound i) =
        (PreprocessTable.commonPacket bound i).flatMap projectMove := by
  have h := PreprocessTable.commonPacket_spec hi
  have mem : (PreprocessTable.commonPacket bound i).flatMap projectMove ∈
      Cube.PreprocessTable.prefixes bound := by
    apply List.mem_filter.mpr
    exact ⟨(Cube.mem_referenceWords _ _).mpr ((projectWord_length_le _).trans h.1),
      List.all_eq_true.mpr fun t ht => beq_iff_eq.mpr (projected_common_scope _ h.2 t ht)⟩
  obtain ⟨hp, hle, hget⟩ := wordID_spec mem
  exact ⟨by unfold evenCommonID; omega, hget⟩

theorem evenLocalID_correct {bound i : Nat}
    (hi : (PreprocessTable.localPacket bound i).length ≤ bound) :
    0 < evenLocalID bound i ∧ evenLocalID bound i ≤ (Cube.referenceWords bound).length ∧
      Cube.PreprocessTable.correction bound (evenLocalID bound i) =
        (PreprocessTable.localPacket bound i).flatMap projectMove :=
  wordID_spec ((Cube.mem_referenceWords _ _).mpr ((projectWord_length_le _).trans hi))

/-- Translate the chosen reference indices with one fixed table lookup
at each depth. The input and the other solver memory are framed. -/
theorem translate_local_ids {W bound : Nat} (l : Cube.PreprocessLookupRAM.Layout) (x : Data 10)
    (hr : Cube.PreprocessLookupRAM.Registers l x)
    (hc : x.regs Cube.PreprocessLookupRAM.cursor = 0) (hl : x.regs Cube.PreprocessLookupRAM.live = 1)
    (hkeys : l.keys + l.count ≤ l.dest) (htable : l.table + l.tableSize ≤ l.dest)
    (hfit : Fits W (l.dest + l.count))
    (hvalid : ∀ i < l.count, x.mem (l.keys + i) < l.tableSize)
    (table : ∀ i < l.tableSize, x.mem (l.table + i) = evenLocalID bound i) :
    ∃ y, ExecWithin W Cube.PreprocessLookupRAM.code x y (12 * l.count + 2) ∧
      (∀ i < l.count, y.mem (l.dest + i) = evenLocalID bound (x.mem (l.keys + i))) ∧
      ∀ a, a < l.dest ∨ l.dest + l.count ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, run, _, replay, frame⟩ :=
    Cube.PreprocessLookupRAM.exec l x hr hc hl hkeys htable hfit hvalid
  exact ⟨y, run, fun i hi => (replay i hi).trans (table _ (hvalid i hi)), frame⟩

theorem exec_colors {W bound : Nat} (l : Cube.CenterReplayPass.Layout)
    (h : Cube.CenterReplayPass.Valid W l) (q : State l.m) (x : Data 23)
    (hr : Cube.CenterReplayPass.Registers l x) (hc : x.regs Cube.CenterReplayPass.cursor = 0)
    (ht : Cube.CenterReplayPass.Table l bound x.mem) (hids : ∀ a < l.m, x.mem (l.ids + a) < l.radix)
    (hraw : Cube.CenterPlanRAM.InputColors l.colors (restrict q) x.mem)
    (common : List (Move 1)) (packets : Fin l.m → List (Move 1))
    (hcommon : Cube.PreprocessTable.outerPacket bound l.prefixID = common.flatMap projectMove)
    (hpackets : ∀ j : Fin l.m, Cube.PreprocessTable.correction bound (x.mem (l.ids + j.val)) =
      (packets j).flatMap projectMove)
    (neutral : ∀ j : Fin l.m, eval (localAction none) (packets j) = 1) :
    ∃ y, ExecWithin W Cube.CenterReplayPass.code x y (497 * (l.m * l.m) + 2) ∧
      Cube.CenterPlanRAM.InputColors l.colors (restrict (execute (assemblePackets common packets) q))
        y.mem ∧
      ∀ a, (a < l.colors ∨ Cube.CenterReplayPass.colorEnd l ≤ a) →
        (a < l.scratch ∨ l.scratch + 24 ≤ a) → y.mem a = x.mem a := by
  have ne (j : Fin l.m) :
      eval (Cube.projectMove 0) (Cube.PreprocessTable.correction bound (x.mem (l.ids + j.val))) = 1 := by
    rw [hpackets j]
    exact projected_packet_neutral _ (neutral j)
  obtain ⟨y, run, output, frame⟩ :=
    Cube.CenterReplayPass.exec_colors l h (restrict q) x hr hc ht hids hraw ne
  refine ⟨y, run, ?_, frame⟩
  rw [restrict_execute, project_assemblePackets]
  simpa only [hcommon, hpackets] using output

end Rubik.Cube.Odd.PreprocessReplay
