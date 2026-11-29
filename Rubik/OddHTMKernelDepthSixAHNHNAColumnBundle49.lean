module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart490
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart491
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart492
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart493
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart494
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart495
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart496
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart497
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart498
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart499
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle49 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1960, ahnhnaColumnBlock1961, ahnhnaColumnBlock1962, ahnhnaColumnBlock1963,
  ahnhnaColumnBlock1964, ahnhnaColumnBlock1965, ahnhnaColumnBlock1966, ahnhnaColumnBlock1967,
  ahnhnaColumnBlock1968, ahnhnaColumnBlock1969, ahnhnaColumnBlock1970, ahnhnaColumnBlock1971,
  ahnhnaColumnBlock1972, ahnhnaColumnBlock1973, ahnhnaColumnBlock1974, ahnhnaColumnBlock1975,
  ahnhnaColumnBlock1976, ahnhnaColumnBlock1977, ahnhnaColumnBlock1978, ahnhnaColumnBlock1979,
  ahnhnaColumnBlock1980, ahnhnaColumnBlock1981, ahnhnaColumnBlock1982, ahnhnaColumnBlock1983,
  ahnhnaColumnBlock1984, ahnhnaColumnBlock1985, ahnhnaColumnBlock1986, ahnhnaColumnBlock1987,
  ahnhnaColumnBlock1988, ahnhnaColumnBlock1989, ahnhnaColumnBlock1990, ahnhnaColumnBlock1991,
  ahnhnaColumnBlock1992, ahnhnaColumnBlock1993, ahnhnaColumnBlock1994, ahnhnaColumnBlock1995,
  ahnhnaColumnBlock1996, ahnhnaColumnBlock1997, ahnhnaColumnBlock1998, ahnhnaColumnBlock1999
], rfl⟩

theorem ahnhnaColumnBundle49_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1960 + i.val)) (ahnhnaColumnBundle49.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1960_checked
  · exact ahnhnaColumnBlock1961_checked
  · exact ahnhnaColumnBlock1962_checked
  · exact ahnhnaColumnBlock1963_checked
  · exact ahnhnaColumnBlock1964_checked
  · exact ahnhnaColumnBlock1965_checked
  · exact ahnhnaColumnBlock1966_checked
  · exact ahnhnaColumnBlock1967_checked
  · exact ahnhnaColumnBlock1968_checked
  · exact ahnhnaColumnBlock1969_checked
  · exact ahnhnaColumnBlock1970_checked
  · exact ahnhnaColumnBlock1971_checked
  · exact ahnhnaColumnBlock1972_checked
  · exact ahnhnaColumnBlock1973_checked
  · exact ahnhnaColumnBlock1974_checked
  · exact ahnhnaColumnBlock1975_checked
  · exact ahnhnaColumnBlock1976_checked
  · exact ahnhnaColumnBlock1977_checked
  · exact ahnhnaColumnBlock1978_checked
  · exact ahnhnaColumnBlock1979_checked
  · exact ahnhnaColumnBlock1980_checked
  · exact ahnhnaColumnBlock1981_checked
  · exact ahnhnaColumnBlock1982_checked
  · exact ahnhnaColumnBlock1983_checked
  · exact ahnhnaColumnBlock1984_checked
  · exact ahnhnaColumnBlock1985_checked
  · exact ahnhnaColumnBlock1986_checked
  · exact ahnhnaColumnBlock1987_checked
  · exact ahnhnaColumnBlock1988_checked
  · exact ahnhnaColumnBlock1989_checked
  · exact ahnhnaColumnBlock1990_checked
  · exact ahnhnaColumnBlock1991_checked
  · exact ahnhnaColumnBlock1992_checked
  · exact ahnhnaColumnBlock1993_checked
  · exact ahnhnaColumnBlock1994_checked
  · exact ahnhnaColumnBlock1995_checked
  · exact ahnhnaColumnBlock1996_checked
  · exact ahnhnaColumnBlock1997_checked
  · exact ahnhnaColumnBlock1998_checked
  · exact ahnhnaColumnBlock1999_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
