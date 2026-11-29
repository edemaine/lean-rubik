module

public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart480
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart481
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart482
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart483
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart484
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart485
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart486
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart487
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart488
public import Rubik.OddHTMKernelDepthSixAHNHNAColumnPart489
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open KernelCover PairedPhaseTwo

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def ahnhnaColumnBundle48 : Vector AHNHNAColumnBlock 40 := ⟨#[
  ahnhnaColumnBlock1920, ahnhnaColumnBlock1921, ahnhnaColumnBlock1922, ahnhnaColumnBlock1923,
  ahnhnaColumnBlock1924, ahnhnaColumnBlock1925, ahnhnaColumnBlock1926, ahnhnaColumnBlock1927,
  ahnhnaColumnBlock1928, ahnhnaColumnBlock1929, ahnhnaColumnBlock1930, ahnhnaColumnBlock1931,
  ahnhnaColumnBlock1932, ahnhnaColumnBlock1933, ahnhnaColumnBlock1934, ahnhnaColumnBlock1935,
  ahnhnaColumnBlock1936, ahnhnaColumnBlock1937, ahnhnaColumnBlock1938, ahnhnaColumnBlock1939,
  ahnhnaColumnBlock1940, ahnhnaColumnBlock1941, ahnhnaColumnBlock1942, ahnhnaColumnBlock1943,
  ahnhnaColumnBlock1944, ahnhnaColumnBlock1945, ahnhnaColumnBlock1946, ahnhnaColumnBlock1947,
  ahnhnaColumnBlock1948, ahnhnaColumnBlock1949, ahnhnaColumnBlock1950, ahnhnaColumnBlock1951,
  ahnhnaColumnBlock1952, ahnhnaColumnBlock1953, ahnhnaColumnBlock1954, ahnhnaColumnBlock1955,
  ahnhnaColumnBlock1956, ahnhnaColumnBlock1957, ahnhnaColumnBlock1958, ahnhnaColumnBlock1959
], rfl⟩

theorem ahnhnaColumnBundle48_checked (i : Fin 40) :
    checkAHNHNAColumnBlock (Fin.ofNat 2520 (1920 + i.val)) (ahnhnaColumnBundle48.get i) = true := by
  fin_cases i
  · exact ahnhnaColumnBlock1920_checked
  · exact ahnhnaColumnBlock1921_checked
  · exact ahnhnaColumnBlock1922_checked
  · exact ahnhnaColumnBlock1923_checked
  · exact ahnhnaColumnBlock1924_checked
  · exact ahnhnaColumnBlock1925_checked
  · exact ahnhnaColumnBlock1926_checked
  · exact ahnhnaColumnBlock1927_checked
  · exact ahnhnaColumnBlock1928_checked
  · exact ahnhnaColumnBlock1929_checked
  · exact ahnhnaColumnBlock1930_checked
  · exact ahnhnaColumnBlock1931_checked
  · exact ahnhnaColumnBlock1932_checked
  · exact ahnhnaColumnBlock1933_checked
  · exact ahnhnaColumnBlock1934_checked
  · exact ahnhnaColumnBlock1935_checked
  · exact ahnhnaColumnBlock1936_checked
  · exact ahnhnaColumnBlock1937_checked
  · exact ahnhnaColumnBlock1938_checked
  · exact ahnhnaColumnBlock1939_checked
  · exact ahnhnaColumnBlock1940_checked
  · exact ahnhnaColumnBlock1941_checked
  · exact ahnhnaColumnBlock1942_checked
  · exact ahnhnaColumnBlock1943_checked
  · exact ahnhnaColumnBlock1944_checked
  · exact ahnhnaColumnBlock1945_checked
  · exact ahnhnaColumnBlock1946_checked
  · exact ahnhnaColumnBlock1947_checked
  · exact ahnhnaColumnBlock1948_checked
  · exact ahnhnaColumnBlock1949_checked
  · exact ahnhnaColumnBlock1950_checked
  · exact ahnhnaColumnBlock1951_checked
  · exact ahnhnaColumnBlock1952_checked
  · exact ahnhnaColumnBlock1953_checked
  · exact ahnhnaColumnBlock1954_checked
  · exact ahnhnaColumnBlock1955_checked
  · exact ahnhnaColumnBlock1956_checked
  · exact ahnhnaColumnBlock1957_checked
  · exact ahnhnaColumnBlock1958_checked
  · exact ahnhnaColumnBlock1959_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
