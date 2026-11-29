module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart500
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart501
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart502
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart503
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart504
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart505
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart506
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart507
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart508
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart509
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle50 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock2000, ahnhnaColumnBlock2001, ahnhnaColumnBlock2002, ahnhnaColumnBlock2003,
  ahnhnaColumnBlock2004, ahnhnaColumnBlock2005, ahnhnaColumnBlock2006, ahnhnaColumnBlock2007,
  ahnhnaColumnBlock2008, ahnhnaColumnBlock2009, ahnhnaColumnBlock2010, ahnhnaColumnBlock2011,
  ahnhnaColumnBlock2012, ahnhnaColumnBlock2013, ahnhnaColumnBlock2014, ahnhnaColumnBlock2015,
  ahnhnaColumnBlock2016, ahnhnaColumnBlock2017, ahnhnaColumnBlock2018, ahnhnaColumnBlock2019,
  ahnhnaColumnBlock2020, ahnhnaColumnBlock2021, ahnhnaColumnBlock2022, ahnhnaColumnBlock2023,
  ahnhnaColumnBlock2024, ahnhnaColumnBlock2025, ahnhnaColumnBlock2026, ahnhnaColumnBlock2027,
  ahnhnaColumnBlock2028, ahnhnaColumnBlock2029, ahnhnaColumnBlock2030, ahnhnaColumnBlock2031,
  ahnhnaColumnBlock2032, ahnhnaColumnBlock2033, ahnhnaColumnBlock2034, ahnhnaColumnBlock2035,
  ahnhnaColumnBlock2036, ahnhnaColumnBlock2037, ahnhnaColumnBlock2038, ahnhnaColumnBlock2039
], rfl⟩

theorem ahnhnaColumnBundle50_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (2000 + i.val)) (ahnhnaColumnBundle50.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock2000_checked
  · exact ahnhnaColumnBlock2001_checked
  · exact ahnhnaColumnBlock2002_checked
  · exact ahnhnaColumnBlock2003_checked
  · exact ahnhnaColumnBlock2004_checked
  · exact ahnhnaColumnBlock2005_checked
  · exact ahnhnaColumnBlock2006_checked
  · exact ahnhnaColumnBlock2007_checked
  · exact ahnhnaColumnBlock2008_checked
  · exact ahnhnaColumnBlock2009_checked
  · exact ahnhnaColumnBlock2010_checked
  · exact ahnhnaColumnBlock2011_checked
  · exact ahnhnaColumnBlock2012_checked
  · exact ahnhnaColumnBlock2013_checked
  · exact ahnhnaColumnBlock2014_checked
  · exact ahnhnaColumnBlock2015_checked
  · exact ahnhnaColumnBlock2016_checked
  · exact ahnhnaColumnBlock2017_checked
  · exact ahnhnaColumnBlock2018_checked
  · exact ahnhnaColumnBlock2019_checked
  · exact ahnhnaColumnBlock2020_checked
  · exact ahnhnaColumnBlock2021_checked
  · exact ahnhnaColumnBlock2022_checked
  · exact ahnhnaColumnBlock2023_checked
  · exact ahnhnaColumnBlock2024_checked
  · exact ahnhnaColumnBlock2025_checked
  · exact ahnhnaColumnBlock2026_checked
  · exact ahnhnaColumnBlock2027_checked
  · exact ahnhnaColumnBlock2028_checked
  · exact ahnhnaColumnBlock2029_checked
  · exact ahnhnaColumnBlock2030_checked
  · exact ahnhnaColumnBlock2031_checked
  · exact ahnhnaColumnBlock2032_checked
  · exact ahnhnaColumnBlock2033_checked
  · exact ahnhnaColumnBlock2034_checked
  · exact ahnhnaColumnBlock2035_checked
  · exact ahnhnaColumnBlock2036_checked
  · exact ahnhnaColumnBlock2037_checked
  · exact ahnhnaColumnBlock2038_checked
  · exact ahnhnaColumnBlock2039_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
