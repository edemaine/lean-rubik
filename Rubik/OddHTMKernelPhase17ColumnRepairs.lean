module

public import Rubik.OddHTMKernelPhase17ColumnCover

/-! Saved solutions for the thirty-six outer-edge columns left by the subgroup replay. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

def phase17ColumnRepair4 : Phase17ColumnRepair :=
  ⟨4, [11527], [
  ], [(4, 11527, 4095)]⟩

private theorem phase17ColumnRepair4_checked : phase17ColumnRepair4.check = true := by
  decide +kernel

def phase17ColumnRepair740 : Phase17ColumnRepair :=
  ⟨740, [25230], [
    ⟨(740, 25230, 0), 17, 0x16a02d435704052d2202b⟩,
    ⟨(740, 25230, 1), 17, 0x16a02d490cd4c1100a606⟩,
    ⟨(740, 25230, 2), 17, 0x16a02d43570405016a206⟩,
    ⟨(740, 25230, 3), 17, 0x16a02d434c1491300a606⟩,
    ⟨(740, 25230, 4), 17, 0x16a5a4410cd4c1100a606⟩,
    ⟨(740, 25230, 5), 17, 0x16a02d43570405016a42b⟩,
    ⟨(740, 25230, 6), 17, 0x16a02d434c14350d2202b⟩,
    ⟨(740, 25230, 7), 17, 0x16a02d435704b50d2202b⟩,
    ⟨(740, 25230, 8), 17, 0x16a090411704912482206⟩,
    ⟨(740, 25230, 9), 17, 0x16a5a4410cd4c1216a42b⟩,
    ⟨(740, 25230, 10), 17, 0x16a090410c14c10482206⟩,
    ⟨(740, 25230, 11), 17, 0x60a48b69104825a44110d⟩
  ], []⟩

private theorem phase17ColumnRepair740_checked : phase17ColumnRepair740.check = true := by
  decide +kernel

def phase17ColumnRepair1032 : Phase17ColumnRepair :=
  ⟨1032, [14110, 22424], [
    ⟨(1032, 14110, 0), 17, 0x60ae080c0d05408b6ac88⟩,
    ⟨(1032, 14110, 1), 17, 0x609828684c150606819a9⟩,
    ⟨(1032, 14110, 2), 17, 0x609828684c1391a66ac88⟩,
    ⟨(1032, 14110, 3), 17, 0x609829234cd534260ada9⟩,
    ⟨(1032, 14110, 4), 17, 0x60ae080c0d03b42b819a9⟩,
    ⟨(1032, 14110, 5), 17, 0x609828684c1391ab09888⟩,
    ⟨(1032, 14110, 6), 17, 0x60ae09684c1391ab0ada9⟩,
    ⟨(1032, 14110, 7), 17, 0x609828685703b42609888⟩,
    ⟨(1032, 14110, 8), 17, 0x609828685705408b6ac88⟩,
    ⟨(1032, 14110, 9), 17, 0x609828685703b42b819a9⟩,
    ⟨(1032, 14110, 10), 17, 0x609829234cd5342609888⟩,
    ⟨(1032, 14110, 11), 17, 0x609828684c1391ab0ada9⟩,
    ⟨(1032, 22424, 0), 17, 0x1304cd4b4296a5a121889⟩,
    ⟨(1032, 22424, 1), 17, 0x1304cd406090a20122e08⟩,
    ⟨(1032, 22424, 2), 17, 0x130561486090a20122e08⟩,
    ⟨(1032, 22424, 3), 17, 0x144110234c1304ed590e4⟩,
    ⟨(1032, 22424, 4), 17, 0x130561440882248d81a08⟩,
    ⟨(1032, 22424, 5), 17, 0x130561486088208d81a08⟩,
    ⟨(1032, 22424, 6), 17, 0x130561440882248d82c89⟩,
    ⟨(1032, 22424, 7), 17, 0x1304cd406088208d82c89⟩,
    ⟨(1032, 22424, 8), 17, 0x1334ed219a9805a669887⟩,
    ⟨(1032, 22424, 9), 17, 0x1310cd491a12242821a09⟩,
    ⟨(1032, 22424, 10), 17, 0x1334ed219a8240260ac2a⟩,
    ⟨(1032, 22424, 11), 17, 0x1304cd406088208d81a08⟩
  ], []⟩

private theorem phase17ColumnRepair1032_checked : phase17ColumnRepair1032.check = true := by
  decide +kernel

def phase17ColumnRepair1052 : Phase17ColumnRepair :=
  ⟨1052, [13534, 20380], [
  ], [(1052, 13534, 4095), (1052, 20380, 4095)]⟩

private theorem phase17ColumnRepair1052_checked : phase17ColumnRepair1052.check = true := by
  decide +kernel

def phase17ColumnRepair1456 : Phase17ColumnRepair :=
  ⟨1456, [20520, 26881], [
  ], [(1456, 20520, 4095), (1456, 26881, 4095)]⟩

private theorem phase17ColumnRepair1456_checked : phase17ColumnRepair1456.check = true := by
  decide +kernel

def phase17ColumnRepair1524 : Phase17ColumnRepair :=
  ⟨1524, [37351], [
    ⟨(1524, 37351, 0), 17, 0x13116d440880c090490ed⟩,
    ⟨(1524, 37351, 1), 17, 0x13112169c2d226096ac2d⟩,
    ⟨(1524, 37351, 2), 17, 0x13112169c2d226080982d⟩,
    ⟨(1524, 37351, 3), 17, 0x13110d21da16a2080982d⟩,
    ⟨(1524, 37351, 4), 17, 0x1310c4406092342d4854d⟩,
    ⟨(1524, 37351, 5), 17, 0x13112169c2d220890982d⟩,
    ⟨(1524, 37351, 6), 17, 0x1310c44b4282342d4854d⟩,
    ⟨(1524, 37351, 7), 17, 0x13b424585105c02b22e04⟩,
    ⟨(1524, 37351, 8), 17, 0x1311216a8900a0286ac2d⟩,
    ⟨(1524, 37351, 9), 17, 0x1310c44b429811a44054d⟩,
    ⟨(1524, 37351, 10), 17, 0x16a1a60a20a2182b21a0b⟩,
    ⟨(1524, 37351, 11), 17, 0x1310c44060868601410ed⟩
  ], []⟩

private theorem phase17ColumnRepair1524_checked : phase17ColumnRepair1524.check = true := by
  decide +kernel

def phase17ColumnRepair1840 : Phase17ColumnRepair :=
  ⟨1840, [26787], [
    ⟨(1840, 26787, 0), 17, 0x13048d09a0909c3041170⟩,
    ⟨(1840, 26787, 1), 17, 0x13048d0ac8981e04434d0⟩,
    ⟨(1840, 26787, 2), 17, 0x1311304860a6a204690cd⟩,
    ⟨(1840, 26787, 3), 17, 0x1411a88248d385a622da1⟩,
    ⟨(1840, 26787, 4), 17, 0x13048d09a0881e04434d0⟩,
    ⟨(1840, 26787, 5), 17, 0x13048d09a0881e0449170⟩,
    ⟨(1840, 26787, 6), 17, 0x13048d09a090a88d4b4d0⟩,
    ⟨(1840, 26787, 7), 17, 0x1391ab22e01221ab2350d⟩,
    ⟨(1840, 26787, 8), 17, 0x131104411a76a204690cd⟩,
    ⟨(1840, 26787, 9), 17, 0x1311044c087220302416d⟩,
    ⟨(1840, 26787, 10), 17, 0x134086698305120882604⟩,
    ⟨(1840, 26787, 11), 17, 0x1311304408a0a604690cd⟩
  ], []⟩

private theorem phase17ColumnRepair1840_checked : phase17ColumnRepair1840.check = true := by
  decide +kernel

def phase17ColumnRepair2236 : Phase17ColumnRepair :=
  ⟨2236, [23577, 25440, 37127], [
    ⟨(2236, 23577, 0), 17, 0x121c866a4860a601310e1⟩,
    ⟨(2236, 23577, 1), 17, 0x121c8b0a5a68249058541⟩,
    ⟨(2236, 23577, 2), 17, 0x121c866a1a68249058541⟩,
    ⟨(2236, 23577, 3), 17, 0x12282682426225a430541⟩,
    ⟨(2236, 23577, 4), 17, 0x121c866a4860a09058541⟩,
    ⟨(2236, 23577, 5), 17, 0x121c866a48b821a430541⟩,
    ⟨(2236, 23577, 6), 17, 0x1384d0222062248609c24⟩,
    ⟨(2236, 23577, 7), 17, 0x121c866a1ab225a430541⟩,
    ⟨(2236, 23577, 8), 17, 0x121c866a1a6821a430541⟩,
    ⟨(2236, 23577, 9), 17, 0x121c8b0a02b6a42d590e1⟩,
    ⟨(2236, 23577, 10), 17, 0x121c866a1ab2202d590e1⟩,
    ⟨(2236, 23577, 11), 17, 0x122826822066a201310e1⟩,
    ⟨(2236, 25440, 0), 16, 0x99a969a0780564490e1⟩,
    ⟨(2236, 25440, 1), 17, 0x1328862242a0b521304e1⟩,
    ⟨(2236, 25440, 2), 16, 0x9c8b224305351030521⟩,
    ⟨(2236, 25440, 3), 16, 0x9c280988d534c1404c1⟩,
    ⟨(2236, 25440, 4), 16, 0x99a809887240c4490e1⟩,
    ⟨(2236, 25440, 5), 16, 0x99a8098872416d40541⟩,
    ⟨(2236, 25440, 6), 16, 0x99a80ada76916148541⟩,
    ⟨(2236, 25440, 7), 16, 0x99a80988a0b4c148541⟩,
    ⟨(2236, 25440, 8), 16, 0x99a80ada7690cd40541⟩,
    ⟨(2236, 25440, 9), 16, 0x9c280988d53570484c1⟩,
    ⟨(2236, 25440, 10), 16, 0x99a96ac87240c4490e1⟩,
    ⟨(2236, 25440, 11), 16, 0x99a80adaa804d0410e1⟩,
    ⟨(2236, 37127, 0), 17, 0x1228896988909a0149141⟩,
    ⟨(2236, 37127, 1), 17, 0x121c2821a096982d41141⟩,
    ⟨(2236, 37127, 2), 17, 0x121c2822c8909a0149141⟩,
    ⟨(2236, 37127, 3), 17, 0x121c2981829219a4484e1⟩,
    ⟨(2236, 37127, 4), 17, 0x121c2822c8881890404e1⟩,
    ⟨(2236, 37127, 5), 17, 0x121c2821a0809a0149141⟩,
    ⟨(2236, 37127, 6), 17, 0x13048d4b53021c8909827⟩,
    ⟨(2236, 37127, 7), 17, 0x121c2982e096982d41141⟩,
    ⟨(2236, 37127, 8), 17, 0x122888099a822c2d41141⟩,
    ⟨(2236, 37127, 9), 17, 0x121c2821a096ae0149141⟩,
    ⟨(2236, 37127, 10), 17, 0x121c2822c890ac90404e1⟩,
    ⟨(2236, 37127, 11), 17, 0x121c2821a080ac90404e1⟩
  ], []⟩

private theorem phase17ColumnRepair2236_checked : phase17ColumnRepair2236.check = true := by
  decide +kernel

def phase17ColumnRepair2244 : Phase17ColumnRepair :=
  ⟨2244, [18594, 39386], [
    ⟨(2244, 18594, 0), 17, 0x121c8b8208b0a1a159141⟩,
    ⟨(2244, 18594, 1), 17, 0x121c860a42b2243031141⟩,
    ⟨(2244, 18594, 2), 17, 0x121c860a42b22204584e1⟩,
    ⟨(2244, 18594, 3), 17, 0x12282b6a02b22204584e1⟩,
    ⟨(2244, 18594, 4), 17, 0x121c860a4268203031141⟩,
    ⟨(2244, 18594, 5), 17, 0x1341013920b0c15040510⟩,
    ⟨(2244, 18594, 6), 17, 0x121c860a20622204584e1⟩,
    ⟨(2244, 18594, 7), 17, 0x121c8b8260b6a08d304e1⟩,
    ⟨(2244, 18594, 8), 17, 0x121c860a2062243031141⟩,
    ⟨(2244, 18594, 9), 17, 0x121c860a20b6a604584e1⟩,
    ⟨(2244, 18594, 10), 17, 0x121c860a20b6a08d304e1⟩,
    ⟨(2244, 18594, 11), 17, 0x122826221a60a48d304e1⟩,
    ⟨(2244, 39386, 0), 17, 0x12288882c880ada1410e1⟩,
    ⟨(2244, 39386, 1), 17, 0x121c28699a90988d48541⟩,
    ⟨(2244, 39386, 2), 17, 0x121c28699a882c30490e1⟩,
    ⟨(2244, 39386, 3), 17, 0x121c286ac2822e0440541⟩,
    ⟨(2244, 39386, 4), 17, 0x121c286ac2821830490e1⟩,
    ⟨(2244, 39386, 5), 17, 0x1390c1240886ae0982c27⟩,
    ⟨(2244, 39386, 6), 17, 0x121c286ac29819a1410e1⟩,
    ⟨(2244, 39386, 7), 17, 0x121c28699a90ada1410e1⟩,
    ⟨(2244, 39386, 8), 17, 0x12288881a0869a0440541⟩,
    ⟨(2244, 39386, 9), 17, 0x121c29218896ac8d48541⟩,
    ⟨(2244, 39386, 10), 17, 0x121c2922da882c30490e1⟩,
    ⟨(2244, 39386, 11), 17, 0x121c28699a8819a1410e1⟩
  ], []⟩

private theorem phase17ColumnRepair2244_checked : phase17ColumnRepair2244.check = true := by
  decide +kernel

def phase17ColumnRepair2592 : Phase17ColumnRepair :=
  ⟨2592, [36026], [
    ⟨(2592, 36026, 0), 17, 0x13c0c1411a88111021a01⟩,
    ⟨(2592, 36026, 1), 17, 0x13b56469206691704410d⟩,
    ⟨(2592, 36026, 2), 17, 0x13c024440c1486080a601⟩,
    ⟨(2592, 36026, 3), 17, 0x13c024440c1440890a601⟩,
    ⟨(2592, 36026, 4), 17, 0x13c02448561486096a201⟩,
    ⟨(2592, 36026, 5), 17, 0x1411618288d0ae0b6a48d⟩,
    ⟨(2592, 36026, 6), 17, 0x13b4d024026240cd4912d⟩,
    ⟨(2592, 36026, 7), 17, 0x13c170434282353021a01⟩,
    ⟨(2592, 36026, 8), 17, 0x13b4d02402b691704410d⟩,
    ⟨(2592, 36026, 9), 17, 0x13c0c1411a90c10182e01⟩,
    ⟨(2592, 36026, 10), 17, 0x14c16d09da181a062208d⟩,
    ⟨(2592, 36026, 11), 17, 0x13b5646920b0b4d04410d⟩
  ], []⟩

private theorem phase17ColumnRepair2592_checked : phase17ColumnRepair2592.check = true := by
  decide +kernel

def phase17ColumnRepair3984 : Phase17ColumnRepair :=
  ⟨3984, [20256], [
    ⟨(3984, 20256, 0), 17, 0x133504821aa2408b6ae04⟩,
    ⟨(3984, 20256, 1), 17, 0x13350482487691a66ae04⟩,
    ⟨(3984, 20256, 2), 17, 0x13b4c16988d8248d44124⟩,
    ⟨(3984, 20256, 3), 17, 0x13410d09da46a2080ada1⟩,
    ⟨(3984, 20256, 4), 17, 0x13410d0aa01821a9819a1⟩,
    ⟨(3984, 20256, 5), 17, 0x13410d0aa0182488819a1⟩,
    ⟨(3984, 20256, 6), 17, 0x133504821a70b42609a04⟩,
    ⟨(3984, 20256, 7), 17, 0x1335300a087691a66ae04⟩,
    ⟨(3984, 20256, 8), 17, 0x13412181c3022088819a1⟩,
    ⟨(3984, 20256, 9), 17, 0x13350482487691ab09a04⟩,
    ⟨(3984, 20256, 10), 17, 0x13b56149209691300ac30⟩,
    ⟨(3984, 20256, 11), 17, 0x1335300a087691ab09a04⟩
  ], []⟩

private theorem phase17ColumnRepair3984_checked : phase17ColumnRepair3984.check = true := by
  decide +kernel

def phase17ColumnRepair5167 : Phase17ColumnRepair :=
  ⟨5167, [5160], [
    ⟨(5167, 5160, 1), 16, 0x90c181c8d0b541825b0⟩,
    ⟨(5167, 5160, 2), 16, 0x90cd22a01685500a5b0⟩,
    ⟨(5167, 5160, 4), 16, 0x90cd21da16914d225b0⟩,
    ⟨(5167, 5160, 5), 16, 0x90c169c2d235416a5b0⟩,
    ⟨(5167, 5160, 6), 16, 0x90c18282d0c1446a5b0⟩,
    ⟨(5167, 5160, 7), 16, 0x90cd0a9a180550225b0⟩,
    ⟨(5167, 5160, 9), 16, 0x90cd09e018114d0a5b0⟩,
    ⟨(5167, 5160, 10), 16, 0x90c16a88d24144825b0⟩
  ], [(5167, 5160, 2313)]⟩

private theorem phase17ColumnRepair5167_checked : phase17ColumnRepair5167.check = true := by
  decide +kernel

def phase17ColumnRepair5171 : Phase17ColumnRepair :=
  ⟨5171, [39792], [
    ⟨(5171, 39792, 0), 17, 0x624101310ed4356d21888⟩,
    ⟨(5171, 39792, 1), 17, 0x60a08824150485a60a5a8⟩,
    ⟨(5171, 39792, 2), 17, 0x60a088240ed4920b6a1a8⟩,
    ⟨(5171, 39792, 3), 17, 0x60a088240ed4348b0a5a8⟩,
    ⟨(5171, 39792, 4), 17, 0x624101310ed4356d22da9⟩,
    ⟨(5171, 39792, 5), 17, 0x60a088240ed434866a1a8⟩,
    ⟨(5171, 39792, 6), 17, 0x60a089804e44120b6a1a8⟩,
    ⟨(5171, 39792, 7), 17, 0x60a088241504402682429⟩,
    ⟨(5171, 39792, 8), 17, 0x60a08824150485ab82429⟩,
    ⟨(5171, 39792, 9), 17, 0x60a608804e44c02682429⟩,
    ⟨(5171, 39792, 10), 17, 0x60a08980541405a60a029⟩,
    ⟨(5171, 39792, 11), 17, 0x60a08980541405a60a5a8⟩
  ], []⟩

private theorem phase17ColumnRepair5171_checked : phase17ColumnRepair5171.check = true := by
  decide +kernel

def phase17ColumnRepair5191 : Phase17ColumnRepair :=
  ⟨5191, [9504], [
    ⟨(5191, 9504, 0), 17, 0x6221a4410d03850d34028⟩,
    ⟨(5191, 9504, 1), 17, 0x609828684c150606819a8⟩,
    ⟨(5191, 9504, 2), 17, 0x609828684c15060682c29⟩,
    ⟨(5191, 9504, 3), 17, 0x609829234cd534260ada8⟩,
    ⟨(5191, 9504, 4), 17, 0x60ae080c0d03b42b819a8⟩,
    ⟨(5191, 9504, 5), 17, 0x609828685703b4260ada8⟩,
    ⟨(5191, 9504, 6), 17, 0x609829234cd3c08621829⟩,
    ⟨(5191, 9504, 7), 17, 0x60ae080c0d05408621829⟩,
    ⟨(5191, 9504, 8), 17, 0x60ae080c164511ab0ada8⟩,
    ⟨(5191, 9504, 9), 17, 0x609828685703b42b819a8⟩,
    ⟨(5191, 9504, 10), 17, 0x609828684c15060b21829⟩,
    ⟨(5191, 9504, 11), 17, 0x609828684c1391ab0ada8⟩
  ], []⟩

private theorem phase17ColumnRepair5191_checked : phase17ColumnRepair5191.check = true := by
  decide +kernel

def phase17ColumnRepair5215 : Phase17ColumnRepair :=
  ⟨5215, [27092], [
    ⟨(5215, 27092, 0), 17, 0x13b56469206690c14b521⟩,
    ⟨(5215, 27092, 1), 17, 0x13c0c1411a88111022c90⟩,
    ⟨(5215, 27092, 2), 17, 0x13c024441704c0890a090⟩,
    ⟨(5215, 27092, 3), 17, 0x13b4d024026240cd43521⟩,
    ⟨(5215, 27092, 4), 17, 0x181a08099aa225a982089⟩,
    ⟨(5215, 27092, 5), 17, 0x13b4d024026241614b521⟩,
    ⟨(5215, 27092, 6), 17, 0x13c02448561486080a090⟩,
    ⟨(5215, 27092, 7), 17, 0x13b4d024026240cd49101⟩,
    ⟨(5215, 27092, 8), 17, 0x13c170434282353022c90⟩,
    ⟨(5215, 27092, 9), 17, 0x14116181c30218866a1a1⟩,
    ⟨(5215, 27092, 10), 17, 0x13b5646920b0b56441101⟩,
    ⟨(5215, 27092, 11), 17, 0x13c024440c14408882490⟩
  ], []⟩

private theorem phase17ColumnRepair5215_checked : phase17ColumnRepair5215.check = true := by
  decide +kernel

def phase17ColumnRepair6616 : Phase17ColumnRepair :=
  ⟨6616, [9336, 27031], [
  ], [(6616, 9336, 4095), (6616, 27031, 4095)]⟩

private theorem phase17ColumnRepair6616_checked : phase17ColumnRepair6616.check = true := by
  decide +kernel

def phase17ColumnRepair6948 : Phase17ColumnRepair :=
  ⟨6948, [19156], [
    ⟨(6948, 19156, 0), 17, 0x12202b234c14408981826⟩,
    ⟨(6948, 19156, 1), 17, 0x122026810cd4b4280ac26⟩,
    ⟨(6948, 19156, 2), 17, 0x122026810cd4060881826⟩,
    ⟨(6948, 19156, 3), 17, 0x1220268116148609099ab⟩,
    ⟨(6948, 19156, 4), 17, 0x12202681161486090ac26⟩,
    ⟨(6948, 19156, 5), 17, 0x122488699a43351022206⟩,
    ⟨(6948, 19156, 6), 17, 0x122026810cd40609099ab⟩,
    ⟨(6948, 19156, 7), 17, 0x1221a68056d434886ac2b⟩,
    ⟨(6948, 19156, 8), 17, 0x122026810cd406090ac26⟩,
    ⟨(6948, 19156, 9), 17, 0x1220296ada15b504821ab⟩,
    ⟨(6948, 19156, 10), 17, 0x1220280ac3058524821ab⟩,
    ⟨(6948, 19156, 11), 17, 0x1224886ac2d305302242b⟩
  ], []⟩

private theorem phase17ColumnRepair6948_checked : phase17ColumnRepair6948.check = true := by
  decide +kernel

def phase17ColumnRepair8145 : Phase17ColumnRepair :=
  ⟨8145, [29848], [
  ], [(8145, 29848, 4095)]⟩

private theorem phase17ColumnRepair8145_checked : phase17ColumnRepair8145.check = true := by
  decide +kernel

def phase17ColumnRepair9025 : Phase17ColumnRepair :=
  ⟨9025, [8808, 36356], [
  ], [(9025, 8808, 4095), (9025, 36356, 4095)]⟩

private theorem phase17ColumnRepair9025_checked : phase17ColumnRepair9025.check = true := by
  decide +kernel

def phase17ColumnRepair9537 : Phase17ColumnRepair :=
  ⟨9537, [8856, 20119], [
  ], [(9537, 8856, 4095), (9537, 20119, 4095)]⟩

private theorem phase17ColumnRepair9537_checked : phase17ColumnRepair9537.check = true := by
  decide +kernel

def phase17ColumnRepair11608 : Phase17ColumnRepair :=
  ⟨11608, [22552], [
    ⟨(11608, 22552, 0), 17, 0x1306098048b804c4434e1⟩,
    ⟨(11608, 22552, 1), 17, 0x13352469830229a9819a4⟩,
    ⟨(11608, 22552, 2), 17, 0x13350d09a0469c890ada4⟩,
    ⟨(11608, 22552, 3), 17, 0x1306082360b240cd4b4e1⟩,
    ⟨(11608, 22552, 4), 17, 0x1335246983021e080ada4⟩,
    ⟨(11608, 22552, 5), 17, 0x130608236068056d4b4e1⟩,
    ⟨(11608, 22552, 6), 17, 0x1306082360b2416144141⟩,
    ⟨(11608, 22552, 7), 17, 0x1434cd22a016ac2b225a4⟩,
    ⟨(11608, 22552, 8), 17, 0x13c12d0a42d82c2d34161⟩,
    ⟨(11608, 22552, 9), 17, 0x13060823606804c4434e1⟩,
    ⟨(11608, 22552, 10), 17, 0x1340c4698246a490434e1⟩,
    ⟨(11608, 22552, 11), 17, 0x1335246ae0469c88819a4⟩
  ], []⟩

private theorem phase17ColumnRepair11608_checked : phase17ColumnRepair11608.check = true := by
  decide +kernel

def phase17ColumnRepair12916 : Phase17ColumnRepair :=
  ⟨12916, [12871], [
    ⟨(12916, 12871, 0), 17, 0x123510485502248d31104⟩,
    ⟨(12916, 12871, 1), 17, 0x12342969e0681a043110d⟩,
    ⟨(12916, 12871, 2), 17, 0x12342621c896a1a44c16d⟩,
    ⟨(12916, 12871, 3), 17, 0x1234262188a220305910d⟩,
    ⟨(12916, 12871, 4), 17, 0x12342621c880a5a4410cd⟩,
    ⟨(12916, 12871, 5), 17, 0x12342621c896a1a4410cd⟩,
    ⟨(12916, 12871, 6), 17, 0x123426218870a08d3352d⟩,
    ⟨(12916, 12871, 7), 17, 0x123426228298242d490cd⟩,
    ⟨(12916, 12871, 8), 17, 0x123426218870a6045b52d⟩,
    ⟨(12916, 12871, 9), 17, 0x123426218870a6043110d⟩,
    ⟨(12916, 12871, 10), 17, 0x12342622da78248d3352d⟩,
    ⟨(12916, 12871, 11), 17, 0x12342621c880a02d490cd⟩
  ], []⟩

private theorem phase17ColumnRepair12916_checked : phase17ColumnRepair12916.check = true := by
  decide +kernel

def phase17ColumnRepair15932 : Phase17ColumnRepair :=
  ⟨15932, [7431, 9519], [
    ⟨(15932, 7431, 0), 17, 0x1334260a48b0ae045c130⟩,
    ⟨(15932, 7431, 1), 17, 0x1218260a42d4416d09889⟩,
    ⟨(15932, 7431, 2), 17, 0x1218260a42d440c46ac89⟩,
    ⟨(15932, 7431, 3), 17, 0x1218260a201410cd09889⟩,
    ⟨(15932, 7431, 4), 17, 0x1218260a2014c16d09889⟩,
    ⟨(15932, 7431, 5), 17, 0x12182869110305ab0a208⟩,
    ⟨(15932, 7431, 6), 17, 0x12182b82601410cd09889⟩,
    ⟨(15932, 7431, 7), 17, 0x121828691105c0260a208⟩,
    ⟨(15932, 7431, 8), 17, 0x1218260a42d485646ac89⟩,
    ⟨(15932, 7431, 9), 17, 0x122c8b2208d4c16169828⟩,
    ⟨(15932, 7431, 10), 17, 0x1218260a2014c0c469a08⟩,
    ⟨(15932, 7431, 11), 17, 0x12182b82090490cd09889⟩,
    ⟨(15932, 9519, 0), 17, 0x1412080ac89824866c028⟩,
    ⟨(15932, 9519, 1), 17, 0x1412060a0248188b6a20b⟩,
    ⟨(15932, 9519, 2), 17, 0x1412060a02482da66a20b⟩,
    ⟨(15932, 9519, 3), 17, 0x14120809a088248b09209⟩,
    ⟨(15932, 9519, 4), 17, 0x1412060a5b009a0682486⟩,
    ⟨(15932, 9519, 5), 17, 0x14120809a090a0866c028⟩,
    ⟨(15932, 9519, 6), 17, 0x14348a22488091246a5aa⟩,
    ⟨(15932, 9519, 7), 17, 0x1412060a02482dab0a086⟩,
    ⟨(15932, 9519, 8), 17, 0x14120809a090a60b6c028⟩,
    ⟨(15932, 9519, 9), 17, 0x14120809a090a08b09209⟩,
    ⟨(15932, 9519, 10), 17, 0x1434870a4296c10182607⟩,
    ⟨(15932, 9519, 11), 17, 0x1412060a02482dab0a60b⟩
  ], []⟩

private theorem phase17ColumnRepair15932_checked : phase17ColumnRepair15932.check = true := by
  decide +kernel

def phase17ColumnRepair28036 : Phase17ColumnRepair :=
  ⟨28036, [15860], [
  ], [(28036, 15860, 4095)]⟩

private theorem phase17ColumnRepair28036_checked : phase17ColumnRepair28036.check = true := by
  decide +kernel

def phase17ColumnRepair29428 : Phase17ColumnRepair :=
  ⟨29428, [34552, 36596], [
  ], [(29428, 34552, 4095), (29428, 36596, 4095)]⟩

private theorem phase17ColumnRepair29428_checked : phase17ColumnRepair29428.check = true := by
  decide +kernel

def phase17ColumnRepairs : List Phase17ColumnRepair := [
  phase17ColumnRepair4,
  phase17ColumnRepair740,
  phase17ColumnRepair1032,
  phase17ColumnRepair1052,
  phase17ColumnRepair1456,
  phase17ColumnRepair1524,
  phase17ColumnRepair1840,
  phase17ColumnRepair2236,
  phase17ColumnRepair2244,
  phase17ColumnRepair2592,
  phase17ColumnRepair3984,
  phase17ColumnRepair5167,
  phase17ColumnRepair5171,
  phase17ColumnRepair5191,
  phase17ColumnRepair5215,
  phase17ColumnRepair6616,
  phase17ColumnRepair6948,
  phase17ColumnRepair8145,
  phase17ColumnRepair9025,
  phase17ColumnRepair9537,
  phase17ColumnRepair11608,
  phase17ColumnRepair12916,
  phase17ColumnRepair15932,
  phase17ColumnRepair28036,
  phase17ColumnRepair29428
]

theorem phase17ColumnRepairs_checked : phase17ColumnRepairs.all Phase17ColumnRepair.check = true := by
  simp only [phase17ColumnRepairs, List.all_cons, List.all_nil,
    phase17ColumnRepair4_checked, phase17ColumnRepair740_checked, phase17ColumnRepair1032_checked,
    phase17ColumnRepair1052_checked, phase17ColumnRepair1456_checked, phase17ColumnRepair1524_checked,
    phase17ColumnRepair1840_checked, phase17ColumnRepair2236_checked, phase17ColumnRepair2244_checked,
    phase17ColumnRepair2592_checked, phase17ColumnRepair3984_checked, phase17ColumnRepair5167_checked,
    phase17ColumnRepair5171_checked, phase17ColumnRepair5191_checked, phase17ColumnRepair5215_checked,
    phase17ColumnRepair6616_checked, phase17ColumnRepair6948_checked, phase17ColumnRepair8145_checked,
    phase17ColumnRepair9025_checked, phase17ColumnRepair9537_checked, phase17ColumnRepair11608_checked,
    phase17ColumnRepair12916_checked, phase17ColumnRepair15932_checked, phase17ColumnRepair28036_checked,
    phase17ColumnRepair29428_checked, Bool.and_self]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
