module

public import Rubik.FlatJointMachineEmit
import Mathlib.Tactic

/-! Compose the twenty-one verified passes, keeping the input and the geometry
descriptors immutable and appending to a single move stream. -/

@[expose] public section

namespace Rubik.Flat.JointRouting.SolverRAM

open Cslib.WordRAM
open Rubik.Flat.Ternary.GroupedRAM (encodeMove)

def phaseCode (k : JointCover.Pass) : Code .standard R :=
  .seq (lookupCode k) (.seq stageCode (.seq (afterCode k false) (afterCode k true)))

def bodyCode (ks : List JointCover.Pass) : Code .standard R :=
  ks.foldr (fun k code => .seq (phaseCode k) code) (.op (.copy dest dest))

def phaseRoom (m : ℕ) : ℕ := 36 * m ^ 2 + 2 * m

def phaseTime (t m : ℕ) : ℕ := (18 * blockRows t + 20000) * (m + 1) ^ 2

def Preserve (t m p a : ℕ) : Prop :=
  a < planes t m ∨ (desc t m ≤ a ∧ a < scratch t m) ∨ (out t m ≤ a ∧ a < p)

theorem preserve_mono {t m p q a : ℕ} (h : p ≤ q) :
    Preserve t m p a → Preserve t m q a := fun ha => ha.imp_right (Or.imp_right fun h' =>
      ⟨h'.1, h'.2.trans_le h⟩)

private theorem lookup_preserve {t m p a : ℕ} (hp : Preserve t m p a) :
    a < planes t m ∨ flags t m ≤ a := by
  rcases hp with h | h | h
  · exact .inl h
  · exact .inr ((base_mono t m (show 2 ≤ 3 by decide)).trans h.1)
  · exact .inr ((base_mono t m (show 2 ≤ 9 by decide)).trans h.1)

private theorem stage_preserve {t m p a : ℕ} (hp : Preserve t m p a) :
    a < scratch t m ∨ (out t m ≤ a ∧ a < p) := by
  rcases hp with h | h | h
  · exact .inl (h.trans_le (base_mono t m (by decide)))
  · exact .inl h.2
  · exact .inr h

private theorem after_preserve {t m p q a : ℕ} (hp : p ≤ q) (hq : out t m ≤ p)
    (ha : Preserve t m p a) :
    a < flags t m ∨ (flags t m + m ≤ a ∧ a < q) := by
  rcases ha with h | h | h
  · exact .inl (h.trans_le (base_mono t m (by decide)))
  · exact .inr ⟨(flags_end t m).trans h.1, h.2.trans_le
      ((base_mono t m (show 8 ≤ 9 by decide)).trans (hq.trans hp))⟩
  · exact .inr ⟨(flags_end t m).trans ((base_mono t m (show 3 ≤ 9 by decide)).trans h.1),
      h.2.trans_le hp⟩

structure Image {t m : ℕ} (p : Portfolio t) (q : Input m) (mem : ℕ → ℕ) : Prop where
  input : Lookup.Padded t (raw t m) q mem
  table : LookupRAM.Table t 0 p mem
  headers : Headers t m mem

theorem Image.frame {t m p : ℕ} {plan : Portfolio t} {q : Input m} {mem new : ℕ → ℕ}
    (h : Image plan q mem) (hf : ∀ a, Preserve t m p a → new a = mem a) :
    Image plan q new := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j
    have hs := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hs
    have hj := j.isLt
    have hpad := padded_below t m
    rw [hf _ (.inl (by omega))]
    exact h.input i hi j
  · intro i hi
    rw [hf _ (.inl (by have := table_below t m; omega))]
    exact h.table i hi
  · intro i hi
    apply (h.headers i hi).frame
    intro a ha hb
    have hs := Nat.mul_le_mul_right 17 (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hs
    have hlen : ((FourChoice.StageRAM.fields (stripLayout t m i)).map Prod.snd).length = 17 := rfl
    have hc := descriptor_end (t := t) (m := m) (w := wFor t m)
    change desc t m + Sparse.oddStripCount m (width t (unitFor t m)) * 17 ≤ _ at hc
    have hd : base t m 4 ≤ scratch t m := base_mono t m (by decide)
    change desc t m + i * 17 ≤ a at ha
    change a < desc t m + i * 17 + ((FourChoice.StageRAM.fields (stripLayout t m i)).map Prod.snd).length at hb
    rw [hlen] at hb
    exact hf _ (.inr (.inl ⟨by omega, by omega⟩))

private theorem stage_room {t m : ℕ} (hm : 0 < m) (hw : 0 < wFor t m)
    (hwm : wFor t m ≤ m) (hit : Fin m → Fin m → Fin 4) :
    (FourChoice.StageRAM.stageMoves hm hw hit false).length ≤ 36 * m ^ 2 := by
  let w := wFor t m
  have h := Emit.stage_length (L := m) hm hw hit (fun _ => Finset.card_image_le.trans_eq (by simp))
  have hs : (m / w + 2) * w ≤ 3 * m := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self m w
    omega
  have ht : m / w + 2 ≤ 3 * m := by have := Nat.div_le_self m w; omega
  refine h.trans ?_
  change (m / w + 2) * (m + 4 * w * m) ≤ _
  calc
    _ = (m / w + 2) * m + 4 * ((m / w + 2) * w) * m := by ring
    _ ≤ (3 * m) * m + 4 * (3 * m) * m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
    _ ≤ _ := by nlinarith


private theorem phase_length_room {t m : ℕ} (hm : 0 < m) (hw : 0 < wFor t m)
    (hwm : wFor t m ≤ m) (k : JointCover.Pass) (routes : Fin m → Fin m → Fin 2097152) :
    (Emit.phase hm hw k.val routes).length ≤ phaseRoom m := by
  have hs := stage_room hm hw hwm (symbols (wFor t m) k.val routes)
  have h₀ := Emit.afterWord_length m (wFor t m) k.val false
  have h₁ := Emit.afterWord_length m (wFor t m) k.val true
  simp only [Emit.phase, List.length_append, phaseRoom]
  omega

theorem phase_exec {t m : ℕ} (k : JointCover.Pass) (p : Portfolio t) (ht : 0 < t)
    (q : Input m) (hm : 0 < m) (hw : 0 < wFor t m) (hwm : wFor t m ≤ m)
    (hb : m.log2 + 1 ≤ 2 * wFor t m)
    (x : Data R) (hr : Reads t m x) (n : ℕ) (hn : x.regs dest = n)
    (hstart : out t m ≤ n) (hroom : n + phaseRoom m ≤ limit t m)
    (hI : Image p q x.mem) :
    let word := Emit.phase hm hw k.val (codes p ht (unitFor t m) q)
    ∃ y, ExecWithin (wordWidth t m) (phaseCode k) x y (phaseTime t m) ∧
      Reads t m y ∧ y.regs dest = n + word.length ∧ Block.HoldsList n (word.map encodeMove) y.mem ∧
      ∀ a, Preserve t m n a → y.mem a = x.mem a := by
  let v := FourChoice.StageRAM.stageMoves hm hw (hit p ht q k) false
  let w₀ := Emit.afterWord m (wFor t m) k.val false
  let w₁ := Emit.afterWord m (wFor t m) k.val true
  have hl : v.length ≤ 36 * m ^ 2 := stage_room hm hw hwm _
  have h₀ : w₀.length ≤ m := Emit.afterWord_length m (wFor t m) k.val false
  have hflags : flags t m + m ≤ out t m := (flags_end t m).trans (base_mono t m (by decide))
  obtain ⟨a, ha, har, had, hap, haf⟩ := lookup_exec k p ht q x hr hI.input hI.table
  have hh := (hI.frame (p := n) (fun r hp => haf r (lookup_preserve hp))).headers
  obtain ⟨b, hbs, hbr, hbd, hbw, hbf⟩ := stage_exec ht hm hw hwm hb a har n (had.trans hn)
    hstart (by unfold phaseRoom at hroom; omega) _ hap hh
  obtain ⟨c, hc, hcr, hcd, hcw, hcf⟩ := after_exec k false ht hwm b hbr (n + v.length) hbd
    (by omega) (by unfold phaseRoom at hroom; omega)
  obtain ⟨d, hd, hdr, hdd, hdw, hdf⟩ := after_exec k true ht hwm c hcr
    (n + v.length + w₀.length) hcd (by omega) (by unfold phaseRoom at hroom; omega)
  have hv : Block.HoldsList n (v.map encodeMove) c.mem :=
    hbw.frame (fun a hge hlt =>
      hcf a (.inr ⟨hflags.trans (hstart.trans hge), by simpa using hlt⟩))
  have hv' : Block.HoldsList n ((v ++ w₀).map encodeMove) c.mem := by
    rw [List.map_append]
    exact hv.append (by simpa only [List.length_map] using hcw)
  have hprev : Block.HoldsList n ((v ++ w₀).map encodeMove) d.mem :=
    hv'.frame (fun a hge hlt =>
      hdf a (.inr ⟨hflags.trans (hstart.trans hge), by simpa [Nat.add_assoc] using hlt⟩))
  have hf : Block.HoldsList n ((v ++ w₀ ++ w₁).map encodeMove) d.mem := by
    rw [List.map_append]
    exact hprev.append (by simpa only [List.length_map, List.length_append, Nat.add_assoc] using hdw)
  refine ⟨d, (ha.seq (hbs.seq (hc.seq hd))).mono ?_, hdr, ?_, hf, ?_⟩
  · unfold phaseTime
    ring_nf
    omega
  · simpa only [Emit.phase, List.length_append, Nat.add_assoc, hit, v, w₀, w₁] using hdd
  · intro a h
    have hC := hcf a (after_preserve (show n ≤ n + v.length by omega) hstart h)
    have hD := hdf a (after_preserve (show n ≤ n + v.length + w₀.length by omega) hstart h)
    exact hD.trans (hC.trans ((hbf a (stage_preserve h)).trans (haf a (lookup_preserve h))))

theorem body_exec {t m : ℕ} (p : Portfolio t) (ht : 0 < t)
    (q : Input m) (hm : 0 < m) (hw : 0 < wFor t m) (hwm : wFor t m ≤ m)
    (hb : m.log2 + 1 ≤ 2 * wFor t m) (ks : List JointCover.Pass)
    (x : Data R) (hr : Reads t m x) (n : ℕ) (hn : x.regs dest = n)
    (hstart : out t m ≤ n) (hroom : n + ks.length * phaseRoom m ≤ limit t m)
    (hI : Image p q x.mem) :
    let moves := ks.flatMap fun k => Emit.phase hm hw k.val (codes p ht (unitFor t m) q)
    ∃ y, ExecWithin (wordWidth t m) (bodyCode ks) x y (ks.length * phaseTime t m + 1) ∧
      Reads t m y ∧ y.regs dest = n + moves.length ∧ Block.HoldsList n (moves.map encodeMove) y.mem ∧
      ∀ a, Preserve t m n a → y.mem a = x.mem a := by
  induction ks generalizing x n with
  | nil =>
    have he : x.set dest (x.regs dest) = x := by cases x; simp [Data.set]
    refine ⟨x, ?_, hr, by simpa using hn, by simp [Block.holdsList_nil], fun _ _ => rfl⟩
    simpa only [bodyCode, List.foldr_nil, List.length_nil, Nat.zero_mul, Nat.zero_add, he] using
      (ExecWithin.copy (B := .standard) (w := wordWidth t m) (x := x) (d := dest) (s := dest))
  | cons k ks ih =>
    let v := Emit.phase hm hw k.val (codes p ht (unitFor t m) q)
    let words := ks.flatMap fun k => Emit.phase hm hw k.val (codes p ht (unitFor t m) q)
    have hvlen : v.length ≤ phaseRoom m := phase_length_room hm hw hwm k _
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hroom
    obtain ⟨a, ha, har, had, haw, haf⟩ := phase_exec k p ht q hm hw hwm hb x hr n hn hstart
      (by omega) hI
    obtain ⟨b, hbr, hread, hd, hw', hf⟩ := ih a har (n + v.length) had (by omega)
      (by omega) (hI.frame (p := n) haf)
    have hprev : Block.HoldsList n (v.map encodeMove) b.mem := haw.frame (fun i hi hj =>
      hf i (.inr (.inr ⟨by omega, by simpa using hj⟩)))
    refine ⟨b, ?_, hread, ?_, ?_, ?_⟩
    · simpa only [bodyCode, List.foldr_cons, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] using ha.seq hbr
    · simpa only [List.flatMap_cons, List.length_append, Nat.add_assoc] using hd
    · simp only [List.flatMap_cons, List.map_append]
      exact hprev.append (by simpa only [List.length_map] using hw')
    · intro a h
      exact (hf a (preserve_mono (by omega) h)).trans (haf a h)

end Rubik.Flat.JointRouting.SolverRAM
