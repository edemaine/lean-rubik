module

public import Rubik.OddHTMKernelAPrefixShortCoverRange0
public import Rubik.OddHTMKernelAPrefixShortCoverRange30
public import Rubik.OddHTMKernelAPrefixShortCoverRange60
public import Rubik.OddHTMKernelAPrefixShortCoverRange90
public import Rubik.OddHTMKernelAPrefixShortCoverRange120
public import Rubik.OddHTMKernelAPrefixShortCoverRange150
public import Rubik.OddHTMKernelAPrefixShortCoverRange180
public import Rubik.OddHTMKernelAPrefixShortCoverRange210
public import Rubik.OddHTMKernelAPrefixShortCoverRange240
public import Rubik.OddHTMKernelAPrefixShortCoverRange270
public import Rubik.OddHTMKernelAPrefixShortCoverRange300
public import Rubik.OddHTMKernelAPrefixShortCoverRange330
public import Rubik.OddHTMKernelAPrefixShortCoverRange360
public import Rubik.OddHTMKernelAPrefixShortCoverRange390
public import Rubik.OddHTMKernelAPrefixShortCoverRange420
public import Rubik.OddHTMKernelAPrefixShortCoverRange450
public import Rubik.OddHTMKernelAPrefixShortCoverRange480
public import Rubik.OddHTMKernelAPrefixShortCoverRange510
public import Rubik.OddHTMKernelAPrefixShortCoverRange540
public import Rubik.OddHTMKernelAPrefixShortCoverRange570
public import Rubik.OddHTMKernelAPrefixShortCoverRange600
import Mathlib.Tactic

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open CosetBitmap WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def aPrefixShortBlocks (b : Fin 630) : APrefixShortBlock :=
  if b.val < 30 then aPrefixShortBlocksFrom0 b else
  if b.val < 60 then aPrefixShortBlocksFrom30 b else
  if b.val < 90 then aPrefixShortBlocksFrom60 b else
  if b.val < 120 then aPrefixShortBlocksFrom90 b else
  if b.val < 150 then aPrefixShortBlocksFrom120 b else
  if b.val < 180 then aPrefixShortBlocksFrom150 b else
  if b.val < 210 then aPrefixShortBlocksFrom180 b else
  if b.val < 240 then aPrefixShortBlocksFrom210 b else
  if b.val < 270 then aPrefixShortBlocksFrom240 b else
  if b.val < 300 then aPrefixShortBlocksFrom270 b else
  if b.val < 330 then aPrefixShortBlocksFrom300 b else
  if b.val < 360 then aPrefixShortBlocksFrom330 b else
  if b.val < 390 then aPrefixShortBlocksFrom360 b else
  if b.val < 420 then aPrefixShortBlocksFrom390 b else
  if b.val < 450 then aPrefixShortBlocksFrom420 b else
  if b.val < 480 then aPrefixShortBlocksFrom450 b else
  if b.val < 510 then aPrefixShortBlocksFrom480 b else
  if b.val < 540 then aPrefixShortBlocksFrom510 b else
  if b.val < 570 then aPrefixShortBlocksFrom540 b else
  if b.val < 600 then aPrefixShortBlocksFrom570 b else
  aPrefixShortBlocksFrom600 b

attribute [local irreducible] checkAPrefixShortBlock

private theorem aPrefixShortBlocks_checked (b : Fin 630) :
    checkAPrefixShortBlock phase17ColumnLayer16 prefixLaneWordLayer16 extraAPrefixRepairs b (aPrefixShortBlocks b) = true := by
  unfold aPrefixShortBlocks
  by_cases below30 : b.val < 30
  · rw [if_pos below30]
    exact aPrefixShortBlocksFrom0_checked b (Nat.zero_le _) below30
  rw [if_neg below30]
  by_cases below60 : b.val < 60
  · rw [if_pos below60]
    exact aPrefixShortBlocksFrom30_checked b (Nat.le_of_not_gt below30) below60
  rw [if_neg below60]
  by_cases below90 : b.val < 90
  · rw [if_pos below90]
    exact aPrefixShortBlocksFrom60_checked b (Nat.le_of_not_gt below60) below90
  rw [if_neg below90]
  by_cases below120 : b.val < 120
  · rw [if_pos below120]
    exact aPrefixShortBlocksFrom90_checked b (Nat.le_of_not_gt below90) below120
  rw [if_neg below120]
  by_cases below150 : b.val < 150
  · rw [if_pos below150]
    exact aPrefixShortBlocksFrom120_checked b (Nat.le_of_not_gt below120) below150
  rw [if_neg below150]
  by_cases below180 : b.val < 180
  · rw [if_pos below180]
    exact aPrefixShortBlocksFrom150_checked b (Nat.le_of_not_gt below150) below180
  rw [if_neg below180]
  by_cases below210 : b.val < 210
  · rw [if_pos below210]
    exact aPrefixShortBlocksFrom180_checked b (Nat.le_of_not_gt below180) below210
  rw [if_neg below210]
  by_cases below240 : b.val < 240
  · rw [if_pos below240]
    exact aPrefixShortBlocksFrom210_checked b (Nat.le_of_not_gt below210) below240
  rw [if_neg below240]
  by_cases below270 : b.val < 270
  · rw [if_pos below270]
    exact aPrefixShortBlocksFrom240_checked b (Nat.le_of_not_gt below240) below270
  rw [if_neg below270]
  by_cases below300 : b.val < 300
  · rw [if_pos below300]
    exact aPrefixShortBlocksFrom270_checked b (Nat.le_of_not_gt below270) below300
  rw [if_neg below300]
  by_cases below330 : b.val < 330
  · rw [if_pos below330]
    exact aPrefixShortBlocksFrom300_checked b (Nat.le_of_not_gt below300) below330
  rw [if_neg below330]
  by_cases below360 : b.val < 360
  · rw [if_pos below360]
    exact aPrefixShortBlocksFrom330_checked b (Nat.le_of_not_gt below330) below360
  rw [if_neg below360]
  by_cases below390 : b.val < 390
  · rw [if_pos below390]
    exact aPrefixShortBlocksFrom360_checked b (Nat.le_of_not_gt below360) below390
  rw [if_neg below390]
  by_cases below420 : b.val < 420
  · rw [if_pos below420]
    exact aPrefixShortBlocksFrom390_checked b (Nat.le_of_not_gt below390) below420
  rw [if_neg below420]
  by_cases below450 : b.val < 450
  · rw [if_pos below450]
    exact aPrefixShortBlocksFrom420_checked b (Nat.le_of_not_gt below420) below450
  rw [if_neg below450]
  by_cases below480 : b.val < 480
  · rw [if_pos below480]
    exact aPrefixShortBlocksFrom450_checked b (Nat.le_of_not_gt below450) below480
  rw [if_neg below480]
  by_cases below510 : b.val < 510
  · rw [if_pos below510]
    exact aPrefixShortBlocksFrom480_checked b (Nat.le_of_not_gt below480) below510
  rw [if_neg below510]
  by_cases below540 : b.val < 540
  · rw [if_pos below540]
    exact aPrefixShortBlocksFrom510_checked b (Nat.le_of_not_gt below510) below540
  rw [if_neg below540]
  by_cases below570 : b.val < 570
  · rw [if_pos below570]
    exact aPrefixShortBlocksFrom540_checked b (Nat.le_of_not_gt below540) below570
  rw [if_neg below570]
  by_cases below600 : b.val < 600
  · rw [if_pos below600]
    exact aPrefixShortBlocksFrom570_checked b (Nat.le_of_not_gt below570) below600
  rw [if_neg below600]
  exact aPrefixShortBlocksFrom600_checked b (Nat.le_of_not_gt below600) b.isLt

public theorem aPrefix_masked_rows (c : Fin 40320) :
    CosetRowSound (eval action (aPrefix.map turnAt)) 17 c (physicalBits ^^^ aPrefixHoles c) :=
  aPrefix_masked_rows_of_short_blocks phase17ColumnLayer16_sound prefixLaneWordLayer16_sound
    extraAPrefixRepairs_sound aPrefixShortBlocks aPrefixShortBlocks_checked c

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
