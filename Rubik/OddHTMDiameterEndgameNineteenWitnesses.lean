module

import Rubik.OddHTMDiameterEndgameNineteenWitnessPart0
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart1
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart2
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart3
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart4
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart5
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart6
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart7
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart8
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart9
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart10
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart11
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart12
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart13
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart14
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart15
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart16
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart17
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart18
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart19
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart20
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart21
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart22
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart23
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart24
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart25
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart26
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart27
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart28
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart29
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart30
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart31
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart32
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart33
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart34
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart35
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart36
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart37
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart38
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart39
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart40
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart41
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart42
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart43
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart44
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart45
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart46
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart47
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart48
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart49
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart50
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart51
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart52
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart53
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart54
import Rubik.OddHTMDiameterEndgameNineteenWitnessPart55
public import Rubik.OddHTMDiameterEndgameNineteenCheck
import Mathlib.Tactic

/-! Assemble the verified endgame witness blocks. -/

public section

namespace Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen

private theorem short_batch (b : Fin 56) (i : Fin 16) :
    checkShortBlock (Fin.ofNat 887 (16 * b.val + i.val)) = true := by
  fin_cases b
  · exact shortBatch0 i
  · exact shortBatch1 i
  · exact shortBatch2 i
  · exact shortBatch3 i
  · exact shortBatch4 i
  · exact shortBatch5 i
  · exact shortBatch6 i
  · exact shortBatch7 i
  · exact shortBatch8 i
  · exact shortBatch9 i
  · exact shortBatch10 i
  · exact shortBatch11 i
  · exact shortBatch12 i
  · exact shortBatch13 i
  · exact shortBatch14 i
  · exact shortBatch15 i
  · exact shortBatch16 i
  · exact shortBatch17 i
  · exact shortBatch18 i
  · exact shortBatch19 i
  · exact shortBatch20 i
  · exact shortBatch21 i
  · exact shortBatch22 i
  · exact shortBatch23 i
  · exact shortBatch24 i
  · exact shortBatch25 i
  · exact shortBatch26 i
  · exact shortBatch27 i
  · exact shortBatch28 i
  · exact shortBatch29 i
  · exact shortBatch30 i
  · exact shortBatch31 i
  · exact shortBatch32 i
  · exact shortBatch33 i
  · exact shortBatch34 i
  · exact shortBatch35 i
  · exact shortBatch36 i
  · exact shortBatch37 i
  · exact shortBatch38 i
  · exact shortBatch39 i
  · exact shortBatch40 i
  · exact shortBatch41 i
  · exact shortBatch42 i
  · exact shortBatch43 i
  · exact shortBatch44 i
  · exact shortBatch45 i
  · exact shortBatch46 i
  · exact shortBatch47 i
  · exact shortBatch48 i
  · exact shortBatch49 i
  · exact shortBatch50 i
  · exact shortBatch51 i
  · exact shortBatch52 i
  · exact shortBatch53 i
  · exact shortBatch54 i
  · exact shortBatch55 i

private theorem short_block (b : Fin 887) : checkShortBlock b = true := by
  let batch : Fin 56 := ⟨b.val / 16, by have := b.isLt; omega⟩
  let offset := Fin.ofNat 16 b.val
  have h : 16 * batch.val + offset.val = b.val := Nat.div_add_mod _ _
  simpa only [h, Fin.ofNat_val_eq_self] using short_batch batch offset

theorem shortChecked (i : ShortIndex) :
    checkShort i = true := by
  let b : Fin 887 := ⟨i.val / 32, by have := i.isLt; omega⟩
  let k := Fin.ofNat 32 i.val
  have hi : shortBlockIndex b k = i := Fin.ext (Nat.div_add_mod _ _)
  have h := List.all_eq_true.mp (short_block b) k (List.mem_finRange k)
  rwa [hi] at h

private theorem old_batch (b : Fin 49) (i : Fin 4) :
    checkOldBlock (Fin.ofNat 193 (4 * b.val + i.val)) = true := by
  fin_cases b
  · exact oldBatch0 i
  · exact oldBatch1 i
  · exact oldBatch2 i
  · exact oldBatch3 i
  · exact oldBatch4 i
  · exact oldBatch5 i
  · exact oldBatch6 i
  · exact oldBatch7 i
  · exact oldBatch8 i
  · exact oldBatch9 i
  · exact oldBatch10 i
  · exact oldBatch11 i
  · exact oldBatch12 i
  · exact oldBatch13 i
  · exact oldBatch14 i
  · exact oldBatch15 i
  · exact oldBatch16 i
  · exact oldBatch17 i
  · exact oldBatch18 i
  · exact oldBatch19 i
  · exact oldBatch20 i
  · exact oldBatch21 i
  · exact oldBatch22 i
  · exact oldBatch23 i
  · exact oldBatch24 i
  · exact oldBatch25 i
  · exact oldBatch26 i
  · exact oldBatch27 i
  · exact oldBatch28 i
  · exact oldBatch29 i
  · exact oldBatch30 i
  · exact oldBatch31 i
  · exact oldBatch32 i
  · exact oldBatch33 i
  · exact oldBatch34 i
  · exact oldBatch35 i
  · exact oldBatch36 i
  · exact oldBatch37 i
  · exact oldBatch38 i
  · exact oldBatch39 i
  · exact oldBatch40 i
  · exact oldBatch41 i
  · exact oldBatch42 i
  · exact oldBatch43 i
  · exact oldBatch44 i
  · exact oldBatch45 i
  · exact oldBatch46 i
  · exact oldBatch47 i
  · exact oldBatch48 i

private theorem old_block (b : Fin 193) : checkOldBlock b = true := by
  let batch : Fin 49 := ⟨b.val / 4, by have := b.isLt; omega⟩
  let offset := Fin.ofNat 4 b.val
  have h : 4 * batch.val + offset.val = b.val := Nat.div_add_mod _ _
  simpa only [h, Fin.ofNat_val_eq_self] using old_batch batch offset

theorem oldChecked (i : DirectIndex) :
    checkOld i = true := by
  let b : Fin 193 := ⟨i.val / 32, by have := i.isLt; omega⟩
  let k := Fin.ofNat 32 i.val
  have hi : oldBlockIndex b k = i := Fin.ext (Nat.div_add_mod _ _)
  have h := List.all_eq_true.mp (old_block b) k (List.mem_finRange k)
  rwa [hi] at h

end Rubik.Cube.Odd.HTM.DiameterEndgame.Nineteen
