module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart240
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart241
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart242
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart243
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart244
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart245
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart246
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart247
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart248
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart249
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle24 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock960, ahnhnaColumnBlock961, ahnhnaColumnBlock962, ahnhnaColumnBlock963,
  ahnhnaColumnBlock964, ahnhnaColumnBlock965, ahnhnaColumnBlock966, ahnhnaColumnBlock967,
  ahnhnaColumnBlock968, ahnhnaColumnBlock969, ahnhnaColumnBlock970, ahnhnaColumnBlock971,
  ahnhnaColumnBlock972, ahnhnaColumnBlock973, ahnhnaColumnBlock974, ahnhnaColumnBlock975,
  ahnhnaColumnBlock976, ahnhnaColumnBlock977, ahnhnaColumnBlock978, ahnhnaColumnBlock979,
  ahnhnaColumnBlock980, ahnhnaColumnBlock981, ahnhnaColumnBlock982, ahnhnaColumnBlock983,
  ahnhnaColumnBlock984, ahnhnaColumnBlock985, ahnhnaColumnBlock986, ahnhnaColumnBlock987,
  ahnhnaColumnBlock988, ahnhnaColumnBlock989, ahnhnaColumnBlock990, ahnhnaColumnBlock991,
  ahnhnaColumnBlock992, ahnhnaColumnBlock993, ahnhnaColumnBlock994, ahnhnaColumnBlock995,
  ahnhnaColumnBlock996, ahnhnaColumnBlock997, ahnhnaColumnBlock998, ahnhnaColumnBlock999
], rfl⟩

theorem ahnhnaColumnBundle24_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (960 + i.val)) (ahnhnaColumnBundle24.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock960_checked
  · exact ahnhnaColumnBlock961_checked
  · exact ahnhnaColumnBlock962_checked
  · exact ahnhnaColumnBlock963_checked
  · exact ahnhnaColumnBlock964_checked
  · exact ahnhnaColumnBlock965_checked
  · exact ahnhnaColumnBlock966_checked
  · exact ahnhnaColumnBlock967_checked
  · exact ahnhnaColumnBlock968_checked
  · exact ahnhnaColumnBlock969_checked
  · exact ahnhnaColumnBlock970_checked
  · exact ahnhnaColumnBlock971_checked
  · exact ahnhnaColumnBlock972_checked
  · exact ahnhnaColumnBlock973_checked
  · exact ahnhnaColumnBlock974_checked
  · exact ahnhnaColumnBlock975_checked
  · exact ahnhnaColumnBlock976_checked
  · exact ahnhnaColumnBlock977_checked
  · exact ahnhnaColumnBlock978_checked
  · exact ahnhnaColumnBlock979_checked
  · exact ahnhnaColumnBlock980_checked
  · exact ahnhnaColumnBlock981_checked
  · exact ahnhnaColumnBlock982_checked
  · exact ahnhnaColumnBlock983_checked
  · exact ahnhnaColumnBlock984_checked
  · exact ahnhnaColumnBlock985_checked
  · exact ahnhnaColumnBlock986_checked
  · exact ahnhnaColumnBlock987_checked
  · exact ahnhnaColumnBlock988_checked
  · exact ahnhnaColumnBlock989_checked
  · exact ahnhnaColumnBlock990_checked
  · exact ahnhnaColumnBlock991_checked
  · exact ahnhnaColumnBlock992_checked
  · exact ahnhnaColumnBlock993_checked
  · exact ahnhnaColumnBlock994_checked
  · exact ahnhnaColumnBlock995_checked
  · exact ahnhnaColumnBlock996_checked
  · exact ahnhnaColumnBlock997_checked
  · exact ahnhnaColumnBlock998_checked
  · exact ahnhnaColumnBlock999_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
