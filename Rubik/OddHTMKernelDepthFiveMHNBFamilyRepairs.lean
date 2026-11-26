module

public import Rubik.OddHTMKernelPackedCosetRepairWord
public import Rubik.OddHTMKernelPhaseLabelPlanes
import Mathlib.Tactic

/-! Check the individually saved solution words at the shared subgroup cover's gaps. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

def mhnbFamilyBase (m : Fin 2) : List (Fin 18) := (#v[[12, 7, 13, 1, 8], [12, 7, 13, 1, 6]] : Vector (List (Fin 18)) 2)[m.val]

def mhnbFamilyUndo (m : Fin 2) : List (Fin 18) := (#v[[6, 1, 13, 7, 14], [8, 1, 13, 7, 14]] : Vector (List (Fin 18)) 2)[m.val]

def mhnbFamilyPosition (m : Fin 2) : PositionPerm := eval action ((mhnbFamilyBase m).map turnAt)

theorem mhnbFamilyUndo_correct (m : Fin 2) :
    eval action ((mhnbFamilyUndo m).map turnAt) = (mhnbFamilyPosition m)⁻¹ := by
  unfold mhnbFamilyPosition
  rw [← eval_undo action inverseTurn inverseTurn_action]
  fin_cases m <;> rfl

def mhnbiRepairWords0 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 1044 0x128a8e9699a13b9645b52d0a1a1410f4,
  decodePackedCosetRepairWord 1055 0xc2b8496a1a453d0d434c48189058554,
  decodePackedCosetRepairWord 1440 0xbeb2096a1a13b02d305446a1a881894,
  decodePackedCosetRepairWord 2244 0xf35709699a13b030405013110d21c34,
  decodePackedCosetRepairWord 2244 0x132e8a969a04538c16a09040501534f4,
  decodePackedCosetRepairWord 2255 0x6dcb0969a04538d04b5415c12d490d4,
  decodePackedCosetRepairWord 2255 0xdb0c204b4cd09d8b234e169a096adb3,
  decodePackedCosetRepairWord 2255 0x13226496a2013bd302182d3410a82a14,
  decodePackedCosetRepairWord 2980 0x100b2c9699a13b101306045410430554,
  decodePackedCosetRepairWord 2980 0x100b309699a13b101306043b52d590f4,
  decodePackedCosetRepairWord 2985 0x132c4e9699a13b1014b4c13b430304f4,
  decodePackedCosetRepairWord 4377 0x13224a96a204530c46a024699a80a834,
  decodePackedCosetRepairWord 7645 0x7bcc6d4916d0a5846c10469c3031214,
  decodePackedCosetRepairWord 8807 0xeda8a969a04539044c0286a601384f4,
  decodePackedCosetRepairWord 9531 0xe3a6a96a2013c50d4916481890584f4,
  decodePackedCosetRepairWord 9531 0xe3a7096a2013c50d434c481890584f4,
  decodePackedCosetRepairWord 9531 0xe3a74d22da90a58d3b42782201221b4,
  decodePackedCosetRepairWord 9532 0xb8aac04b4cd09d86811500988882e13,
  decodePackedCosetRepairWord 9532 0xf35f0969a04538d04b4e45b530484d4,
  decodePackedCosetRepairWord 9532 0x11114496a2045316d3342b0ae086adb4,
  decodePackedCosetRepairWord 9532 0x11115496a2045316d5860b81a086adb4,
  decodePackedCosetRepairWord 9537 0x44c0a87aa072442469889099a6829b4,
  decodePackedCosetRepairWord 9537 0x132e9404b51009de9684d0219a982833,
  decodePackedCosetRepairWord 9538 0x128cea96a1a453d0d4916481890584f4,
  decodePackedCosetRepairWord 10096 0x58040871daa24430341300a48822894,
  decodePackedCosetRepairWord 10096 0x5805287aa0724424698890ac2622834
]

private theorem mhnbiRepairWords0_checked :
    mhnbiRepairWords0.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiRepairWords1 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 11304 0x7be8e96a1a4544c1241043352144154,
  decodePackedCosetRepairWord 11311 0x7bc6096a2045390123570485645b554,
  decodePackedCosetRepairWord 12012 0xc306d484d00a1e44c0cb2342a09834,
  decodePackedCosetRepairWord 13072 0x548cc969a045396d21d702202822894,
  decodePackedCosetRepairWord 13704 0x11252096a1a13b20909c9033429219b4,
  decodePackedCosetRepairWord 13704 0x11252e96a1a13b2090a82d3408882db4,
  decodePackedCosetRepairWord 13704 0x112530969a04530c46a08d4c0e981154,
  decodePackedCosetRepairWord 14944 0x4fd161440290a5870a9a1434900ac34,
  decodePackedCosetRepairWord 15849 0x39af6969a045316d09d618202b23554,
  decodePackedCosetRepairWord 16687 0x5984287a9aa0c42481889099ab22894,
  decodePackedCosetRepairWord 16687 0xb19809699a13b110405a669e0b6a894,
  decodePackedCosetRepairWord 16687 0xb198e9699a13b110405a90a08a23554,
  decodePackedCosetRepairWord 17601 0xbebc096a20453124699b0221ab0aa14,
  decodePackedCosetRepairWord 17601 0xbebc296a1a453cc45402d0a0866a434,
  decodePackedCosetRepairWord 18459 0x107b82969a04538d03413022204404f4,
  decodePackedCosetRepairWord 18460 0x6fe6e9699a13b93042430311ab22614,
  decodePackedCosetRepairWord 18465 0xdb1b296a1a453ceb0b541824866a5b4,
  decodePackedCosetRepairWord 19233 0x6ab09699a13b0c1824248182b6a834,
  decodePackedCosetRepairWord 19279 0xfc0969a04531645b50182030434f4,
  decodePackedCosetRepairWord 19279 0xfd6969a04530d0341046a6044b4f4,
  decodePackedCosetRepairWord 20130 0xcc99680adee0c426819aa221a430614,
  decodePackedCosetRepairWord 20416 0xc30640a430544e132a0140570484f4,
  decodePackedCosetRepairWord 20416 0x7cbc696a2013c5244c0c16982d340f4,
  decodePackedCosetRepairWord 20416 0x7cbd096a2013c50d434c482da45c0f4,
  decodePackedCosetRepairWord 20644 0x6aa096a204530c4311ab699a881834,
  decodePackedCosetRepairWord 20644 0xc3529699a13b0d021da45c1013a494
]

private theorem mhnbiRepairWords1_checked :
    mhnbiRepairWords1.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiRepairWords2 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 22884 0x7728e96a1a453d0d5342b6848b0a214,
  decodePackedCosetRepairWord 23392 0x27820969a04531645b5018203043554,
  decodePackedCosetRepairWord 23392 0x27836969a04530d0341046a6044b554,
  decodePackedCosetRepairWord 23392 0x4fd16d22da90a5900ac2d511aa82094,
  decodePackedCosetRepairWord 23620 0x115809699a13b110340e16ac2869c34,
  decodePackedCosetRepairWord 27240 0xedf0a9699a13b1214920b21c2b21db4,
  decodePackedCosetRepairWord 27240 0xedf0e9699a13b110340e16ac2921db4,
  decodePackedCosetRepairWord 27240 0x11040c969a04531ab805248202681c34,
  decodePackedCosetRepairWord 27242 0x107bc0969a04531645b52d0a1a141154,
  decodePackedCosetRepairWord 27242 0x107bc2969a04530d03413022204404f4,
  decodePackedCosetRepairWord 27242 0x107bcc969a04531645b52d0a48d484f4,
  decodePackedCosetRepairWord 27256 0x130a0e96a1a13b20909c90334286ae14,
  decodePackedCosetRepairWord 27260 0x13226e9699a13b170225b022c860aa14,
  decodePackedCosetRepairWord 28044 0x96c5004b4cd09d86235302242b23553,
  decodePackedCosetRepairWord 28044 0xe91829699a13ba08690cd09a0b69c94,
  decodePackedCosetRepairWord 28799 0xe2d09699a13b0c4540c1234d048614,
  decodePackedCosetRepairWord 28799 0xe2d49699a13b1a9829a1340860a034,
  decodePackedCosetRepairWord 29518 0xc3c4969a04539645b50182030434f4,
  decodePackedCosetRepairWord 30484 0x100b26969a04531300a42722c2809c34,
  decodePackedCosetRepairWord 31276 0x11a149699a13b0c1505a96a42b80494,
  decodePackedCosetRepairWord 31276 0xda5d0969a013bda8234d00988b69db4,
  decodePackedCosetRepairWord 31281 0xb89a896a204531218202d4356d30534,
  decodePackedCosetRepairWord 31284 0x1111449699a13b170225b022c8609db4,
  decodePackedCosetRepairWord 31284 0x11114a9699a13b0c18242481826229b4,
  decodePackedCosetRepairWord 31284 0x11114e969a04531a62410d0a6086a9b4,
  decodePackedCosetRepairWord 31295 0xee20a871daa24424825ab826086a9b4
]

private theorem mhnbiRepairWords2_checked :
    mhnbiRepairWords2.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiRepairWords3 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 31295 0xee20e87aa07244246988882e066aa14,
  decodePackedCosetRepairWord 31295 0xee210871daa2442482026820896a9b4,
  decodePackedCosetRepairWord 31295 0x11040204b51009de80c16d0ac8881c93,
  decodePackedCosetRepairWord 31920 0x120c0096a1a13b10181e0b6a42481894,
  decodePackedCosetRepairWord 32476 0x107b2a06916d4852c540876a1a122213,
  decodePackedCosetRepairWord 32484 0xe3bc0969a04531645b52d0a1a1410f4,
  decodePackedCosetRepairWord 32484 0xe3bc2969a04530d0341302220440554,
  decodePackedCosetRepairWord 32484 0xe3bcc969a04531645b52d0a48d48554,
  decodePackedCosetRepairWord 32495 0x107a6a96a2013c50d491648189058554,
  decodePackedCosetRepairWord 32495 0x107a7096a2013c50d434c48189058554,
  decodePackedCosetRepairWord 32495 0x107a74d22da90a58d540876a1a122214,
  decodePackedCosetRepairWord 33460 0xa074096a1a13b20881da4306080ac94,
  decodePackedCosetRepairWord 33460 0xa074296a1a13b2090a82d3408881894,
  decodePackedCosetRepairWord 33460 0xa074696a1a13b2090a82d591a981894,
  decodePackedCosetRepairWord 35644 0x3d30804b510229904110d5c16d53493,
  decodePackedCosetRepairWord 35649 0xb947096a1a13b0c45b42b0ae086adb4,
  decodePackedCosetRepairWord 36223 0x287b640a43054544305300a60b0a9b4,
  decodePackedCosetRepairWord 36465 0xbebc2969a0453104820870ac8821c94,
  decodePackedCosetRepairWord 36465 0xbebc89699a13b8d0540282360981834,
  decodePackedCosetRepairWord 37640 0x2dfd2d22da90a5896c144684c1391b4,
  decodePackedCosetRepairWord 39034 0x7bc2040a42d3c4e4304ed4c02b22094,
  decodePackedCosetRepairWord 39276 0xacec871daa244248202b221a90a834,
  decodePackedCosetRepairWord 39302 0x5b12696a2013c5244c0c16982d34154,
  decodePackedCosetRepairWord 39302 0x5b13096a2013c50d434c482da45c154,
  decodePackedCosetRepairWord 39806 0xc68c29699a13b206691243352d22614,
  decodePackedCosetRepairWord 40031 0x548d496a204530c45b42b0982822c94
]

private theorem mhnbiRepairWords3_checked :
    mhnbiRepairWords3.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  decide +kernel

def mhnbiRepairWords : List CosetSolutionWord := mhnbiRepairWords0 ++ mhnbiRepairWords1 ++ mhnbiRepairWords2 ++ mhnbiRepairWords3

private theorem mhnbiRepairWords_checked :
    mhnbiRepairWords.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 0) 20) = true := by
  simp only [mhnbiRepairWords, List.all_append, mhnbiRepairWords0_checked, mhnbiRepairWords1_checked, mhnbiRepairWords2_checked, mhnbiRepairWords3_checked, Bool.and_self]

def mhnbgRepairWords0 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 1044 0x128a8e6785a1545a66ada90b5214c0f4,
  decodePackedCosetRepairWord 1055 0xc2b8440ac2d3c4e4405aa6a20b82614,
  decodePackedCosetRepairWord 1440 0xbeb2060a62c23e013b56d33510590f4,
  decodePackedCosetRepairWord 2244 0xf3570b822015312d0a20a0c12d43554,
  decodePackedCosetRepairWord 2244 0x132e8ab82201530d0391a9804c14c0f4,
  decodePackedCosetRepairWord 2255 0x6dcb0b819a1544c16c0cd4b50d3c094,
  decodePackedCosetRepairWord 2255 0xdb0c2b819a43b101541104c02a825b4,
  decodePackedCosetRepairWord 2255 0x132264b819a43b206829a14860b82614,
  decodePackedCosetRepairWord 2980 0x100b2cb819a43b1a60c1703b504410f4,
  decodePackedCosetRepairWord 2980 0x100b30b8220153110385a1698880ac94,
  decodePackedCosetRepairWord 2985 0x132c4eb81a0153930540260988824034,
  decodePackedCosetRepairWord 4377 0x13224ab821a43b101391ab6ae0881214,
  decodePackedCosetRepairWord 7645 0x7bcc7034121699812408b6854d22034,
  decodePackedCosetRepairWord 8807 0xeda8ab81a01531a882888235246a494,
  decodePackedCosetRepairWord 9531 0xe3a6b0335046adc1329a68110469134,
  decodePackedCosetRepairWord 9531 0xe3a7008182d310cc805300982d22a13,
  decodePackedCosetRepairWord 9531 0xe3a7503412169981335612248d4c094,
  decodePackedCosetRepairWord 9532 0xb8aacb821a43b10d0ac2d825a821e14,
  decodePackedCosetRepairWord 9532 0xf35f0b81a01538cd21da4341216a1b4,
  decodePackedCosetRepairWord 9532 0x111144b819a43b20681e04491ab6a5b4,
  decodePackedCosetRepairWord 9532 0x111154b819a43b20681e04491a6221b4,
  decodePackedCosetRepairWord 9537 0x44c0ab819a43b208240ed5c0c181a14,
  decodePackedCosetRepairWord 9537 0x132e94b822043bd243b50d3402a6adb4,
  decodePackedCosetRepairWord 9538 0x128cea40ac2d3c5414120a821a6221b4,
  decodePackedCosetRepairWord 10096 0x58040b819a43b1302288b6988d30614,
  decodePackedCosetRepairWord 10096 0x58052b819a43b208240ed5c0c182c94
]

private theorem mhnbgRepairWords0_checked :
    mhnbgRepairWords0.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgRepairWords1 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 11304 0x7be8eb819a153d30219a1384c14b574,
  decodePackedCosetRepairWord 11311 0x7bc610305a621984485090b42444034,
  decodePackedCosetRepairWord 12012 0xc3070305a621981341018116d0a034,
  decodePackedCosetRepairWord 13072 0x548cc05c11021ded305a90c10d584f3,
  decodePackedCosetRepairWord 13704 0x112520b822043bdb034141340cd0adb4,
  decodePackedCosetRepairWord 13704 0x11252eb821a43b20882888826014c094,
  decodePackedCosetRepairWord 13704 0x112530b821a43b2060a9a6826014c094,
  decodePackedCosetRepairWord 14944 0x4fd1703060b0ad900c0cd8208b6a094,
  decodePackedCosetRepairWord 15849 0x39af6b822043bdb0341413416182c34,
  decodePackedCosetRepairWord 16687 0x59842b81a043bd648288d3056469894,
  decodePackedCosetRepairWord 16687 0xb198005c0d00a98b241504b53030613,
  decodePackedCosetRepairWord 16687 0xb198eb821a43b16481e09690cd0ac94,
  decodePackedCosetRepairWord 17601 0xbebc0b819a43b1a60c0c139110484f4,
  decodePackedCosetRepairWord 17601 0xbebc2b82201531105120482e0922c34,
  decodePackedCosetRepairWord 18459 0x107b830305a6219902248a81104685b4,
  decodePackedCosetRepairWord 18460 0x6fe6eb81a015316431101691ab09db4,
  decodePackedCosetRepairWord 18465 0xdb1b2b81a043bd702242481a0609e14,
  decodePackedCosetRepairWord 19233 0x6ab005c11021ded305a90c124310f3,
  decodePackedCosetRepairWord 19279 0xfc1034121699844410d2416d21834,
  decodePackedCosetRepairWord 19279 0xfd703412169990099aa0b50121c34,
  decodePackedCosetRepairWord 20130 0xcc996b819a43b829219a438561311b4,
  decodePackedCosetRepairWord 20416 0xc3070305a62199039161304e133514,
  decodePackedCosetRepairWord 20416 0x7cbc7034121699815856d825a1491b4,
  decodePackedCosetRepairWord 20416 0x7cbd103412169981334cd8208d411b4,
  decodePackedCosetRepairWord 20644 0x6aa0b819a43b20681e04491ab6a034,
  decodePackedCosetRepairWord 20644 0xc352b819a43b10154121440276a094
]

private theorem mhnbgRepairWords1_checked :
    mhnbgRepairWords1.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgRepairWords2 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 22884 0x7728eb819a43b1a60c0c1505244c154,
  decodePackedCosetRepairWord 23392 0x278210341216999009a070b4e923614,
  decodePackedCosetRepairWord 23392 0x27836081a090b4cc805645348623613,
  decodePackedCosetRepairWord 23392 0x4fd1640ac2d3c4e4334260a5a7490f4,
  decodePackedCosetRepairWord 23620 0x11580b821a43b0cd810c14411022834,
  decodePackedCosetRepairWord 27240 0xedf0a05c0d00a98b241504b5305c093,
  decodePackedCosetRepairWord 27240 0xedf0eb821a43b0cd810c144121829b4,
  decodePackedCosetRepairWord 27240 0x11040cb821a43b0c153489685644c154,
  decodePackedCosetRepairWord 27242 0x107bc103060b0ad81685a80a9aa69a14,
  decodePackedCosetRepairWord 27242 0x107bc303412169984485300b4c169a14,
  decodePackedCosetRepairWord 27242 0x107bcc081a090b4cc805643c02b80493,
  decodePackedCosetRepairWord 27256 0x130a0e6705a453d0169d643120821e14,
  decodePackedCosetRepairWord 27260 0x13226eb821a43b9016adb00a02b804f4,
  decodePackedCosetRepairWord 28044 0x96c50b82201532088288882090491b4,
  decodePackedCosetRepairWord 28044 0xe9182b819a43b88d4860b690c148554,
  decodePackedCosetRepairWord 28799 0xe2d0b81a01530d05912d2408b69c94,
  decodePackedCosetRepairWord 28799 0xe2d4b81a01531645b5100b42b82894,
  decodePackedCosetRepairWord 29518 0xc3c46785a1545a8220866916159154,
  decodePackedCosetRepairWord 30484 0x100b26b822043bc905b5502208969894,
  decodePackedCosetRepairWord 31276 0x11a14b81a01531a96a02d411a982894,
  decodePackedCosetRepairWord 31276 0xda5d0b819a43b1b04b42b690c14b4f4,
  decodePackedCosetRepairWord 31281 0xb89a8b81a043bc30590c4819a982894,
  decodePackedCosetRepairWord 31284 0x111144b822043bda60b52181d615c0f4,
  decodePackedCosetRepairWord 31284 0x11114ab821a43b9016adb00a5a6690f4,
  decodePackedCosetRepairWord 31284 0x11114eb821a43b9016adb00a02b80554,
  decodePackedCosetRepairWord 31295 0xee20ab819a43b1302288b6ada134094
]

private theorem mhnbgRepairWords2_checked :
    mhnbgRepairWords2.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgRepairWords3 : List CosetSolutionWord := [
  decodePackedCosetRepairWord 31295 0xee20eb819a43b10469e0b22c8d5c094,
  decodePackedCosetRepairWord 31295 0xee210b819a43b1046a9a66ada134094,
  decodePackedCosetRepairWord 31295 0x110402b822043bcc13b5703348a82e14,
  decodePackedCosetRepairWord 31920 0x120c00b819a43b0cd42a015b48881c94,
  decodePackedCosetRepairWord 32476 0x107b2a0819a82356c0a2066852d0b513,
  decodePackedCosetRepairWord 32484 0xe3bc103060b0ad81685a80a9a7819b4,
  decodePackedCosetRepairWord 32484 0xe3bc303412169990099a72412d829b4,
  decodePackedCosetRepairWord 32484 0xe3bcc081a090b4cc805645348b68493,
  decodePackedCosetRepairWord 32495 0x107a6b03412169981584c1221a143434,
  decodePackedCosetRepairWord 32495 0x107a710335046ad8d484e14c0cd4c154,
  decodePackedCosetRepairWord 32495 0x107a7503060b0ad8459130412044b614,
  decodePackedCosetRepairWord 33460 0xa0740b821a43b20881c286a02d48614,
  decodePackedCosetRepairWord 33460 0xa0742b821a43b2060a9ab221a440614,
  decodePackedCosetRepairWord 33460 0xa0746b822043bdb0340e4335646ac94,
  decodePackedCosetRepairWord 35644 0x3d308b819a43b1a8821ab6ac2d54034,
  decodePackedCosetRepairWord 35649 0xb9470b819a43b1b04b42b690c14b554,
  decodePackedCosetRepairWord 36223 0x287b640ac30544e1334e44b4286ac34,
  decodePackedCosetRepairWord 36465 0xbebc2b822043bc905b550220880ac34,
  decodePackedCosetRepairWord 36465 0xbebc805c10d0a9e96910d3c0c4310f3,
  decodePackedCosetRepairWord 37640 0x2dfd2081a090b4cc219a1385a182033,
  decodePackedCosetRepairWord 39034 0x7bc2040ac2d3c5414117022e09229b4,
  decodePackedCosetRepairWord 39276 0xacecb819a43b1046a9a66ada1591b4,
  decodePackedCosetRepairWord 39302 0x5b12703060b0ad9058604590c169834,
  decodePackedCosetRepairWord 39302 0x5b1310335046adc1484c469d6180514,
  decodePackedCosetRepairWord 39806 0xc68c26234e40b8c1441444c0ed22434,
  decodePackedCosetRepairWord 40031 0x548d4b819a43b206829a14408b22494
]

private theorem mhnbgRepairWords3_checked :
    mhnbgRepairWords3.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  decide +kernel

def mhnbgRepairWords : List CosetSolutionWord := mhnbgRepairWords0 ++ mhnbgRepairWords1 ++ mhnbgRepairWords2 ++ mhnbgRepairWords3

private theorem mhnbgRepairWords_checked :
    mhnbgRepairWords.all (CosetSolutionWord.checkBitPlanes (mhnbFamilyUndo 1) 20) = true := by
  simp only [mhnbgRepairWords, List.all_append, mhnbgRepairWords0_checked, mhnbgRepairWords1_checked, mhnbgRepairWords2_checked, mhnbgRepairWords3_checked, Bool.and_self]

def mhnbFamilyRepairWords (m : Fin 2) : List CosetSolutionWord :=
  (#v[mhnbiRepairWords, mhnbgRepairWords] : Vector (List CosetSolutionWord) 2)[m.val]

theorem mhnbFamilyRepairWords_checked (m : Fin 2) :
    (mhnbFamilyRepairWords m).all (CosetSolutionWord.check (mhnbFamilyUndo m) 20) = true := by
  rw [← CosetSolutionWord.checkBitPlanes_eq]
  fin_cases m
  · exact mhnbiRepairWords_checked
  · exact mhnbgRepairWords_checked

theorem mhnbFamilyRepairWords_sound (m : Fin 2) (corner : Fin 40320) :
    CosetRowSound (mhnbFamilyPosition m) 20 corner (CosetSolutionWord.rows (mhnbFamilyRepairWords m) corner) :=
  CosetSolutionWord.rows_sound (mhnbFamilyUndo_correct m) (mhnbFamilyRepairWords_checked m) corner

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
