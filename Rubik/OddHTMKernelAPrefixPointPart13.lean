module

public import Rubik.OddHTMKernelCosetSolutionWords
import Mathlib.Tactic

/-! Replay saved words for positions in the A coset. -/

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 8192
set_option maxHeartbeats 0

set_option Elab.async false

def aPrefixPointWords104 : List CosetSolutionWord := [
  ⟨(21856, 36975, 1), 17, 0x5520270288610ccd50564⟩,
  ⟨(21856, 36975, 2), 17, 0xa00d608092d1a5b00ae06⟩,
  ⟨(21856, 36975, 7), 16, 0x12c2c5c16161de44b531⟩,
  ⟨(21856, 36975, 8), 17, 0xa00d608092d1a5b00982b⟩,
  ⟨(21856, 36975, 10), 17, 0x5520270288610d3039104⟩,
  ⟨(21856, 36975, 11), 17, 0x21a8ad2984a1c0076a60b⟩,
  ⟨(21973, 12531, 0), 17, 0x24088b140a82a9b049206⟩,
  ⟨(21973, 12531, 2), 17, 0x10505a719c3012c815b544⟩,
  ⟨(21973, 12531, 4), 17, 0xd3860a1a82d1188134141⟩,
  ⟨(21973, 12531, 5), 17, 0x2435e678589628244860b⟩,
  ⟨(21973, 12531, 7), 17, 0x10505a719c3011a0d340e4⟩,
  ⟨(21973, 12542, 0), 17, 0xa0c0b05060729881334e4⟩,
  ⟨(21973, 12542, 2), 17, 0x405a8205ab6c5112396e⟩,
  ⟨(21973, 12542, 3), 17, 0x70b4ad385aa2ac815c0e1⟩,
  ⟨(21973, 12542, 5), 17, 0x440898348b6c5310b8ce⟩,
  ⟨(21973, 12542, 8), 17, 0x70b4ad385aa29a0d33541⟩
]

private theorem aPrefixPointWords104_checked : aPrefixPointWords104.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords105 : List CosetSolutionWord := [
  ⟨(21973, 12542, 9), 17, 0x33c8c4390a692043410c⟩,
  ⟨(21973, 12542, 11), 17, 0xa0c0b0506072ae0d5c144⟩,
  ⟨(21973, 17457, 0), 17, 0x70c0703860a1a4814b544⟩,
  ⟨(21973, 17457, 1), 17, 0x2585ab205a86bd6f2310c⟩,
  ⟨(21973, 17457, 3), 17, 0xa0b46d505a71a08144141⟩,
  ⟨(21973, 17457, 4), 17, 0x25c086834886bccf0b12c⟩,
  ⟨(21973, 17457, 6), 17, 0x24c48e5b0eb692044c16e⟩,
  ⟨(21973, 17457, 8), 17, 0x70c0703860a1a20d440e4⟩,
  ⟨(21973, 17457, 11), 17, 0xa0b46d505a71a60d4b4e1⟩,
  ⟨(21973, 17460, 0), 17, 0x580880406b19db031209⟩,
  ⟨(21973, 17460, 1), 17, 0x10385aa2a83002081434e4⟩,
  ⟨(21973, 17460, 4), 17, 0x5b629885c671c2430608⟩,
  ⟨(21973, 17460, 5), 17, 0xd5060729c2d024814c0e1⟩,
  ⟨(21973, 17460, 10), 17, 0x10385aa2a8300260d4c144⟩,
  ⟨(22080, 5161, 3), 17, 0x2434a90286b02da824141⟩,
  ⟨(22080, 5161, 4), 17, 0x2220080344601e014348b⟩
]

private theorem aPrefixPointWords105_checked : aPrefixPointWords105.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords106 : List CosetSolutionWord := [
  ⟨(22080, 5161, 6), 17, 0x222c90405a70185002008⟩,
  ⟨(22083, 3878, 0), 17, 0x8034c25b4091b54d10cf0⟩,
  ⟨(22083, 3878, 1), 16, 0x401a612da0489b023607⟩,
  ⟨(22083, 3878, 3), 17, 0x24c089834862012068cc3⟩,
  ⟨(22083, 3878, 4), 17, 0x45960150da90ada60b40b⟩,
  ⟨(22083, 3878, 5), 17, 0x244029205a62010080d63⟩,
  ⟨(22083, 3878, 6), 17, 0x8034c25b4092b4ed114ed⟩,
  ⟨(22083, 3878, 8), 17, 0x8034c25b4091c15010ced⟩,
  ⟨(22083, 3878, 9), 17, 0x2485a8205a62010080d63⟩,
  ⟨(22083, 3878, 10), 17, 0x8034c25b4091b6002a9b0⟩,
  ⟨(22083, 3878, 11), 17, 0x2589a548ce92342d58525⟩,
  ⟨(22087, 17588, 0), 17, 0x38120a038b01b06b68541⟩,
  ⟨(22087, 17588, 7), 17, 0x3540254154330967810e1⟩,
  ⟨(22090, 28186, 2), 17, 0xb2ac2450d21589216a48b⟩,
  ⟨(22090, 28186, 5), 17, 0x2305a6834882096281505⟩,
  ⟨(22090, 28186, 7), 17, 0x5539634c0ac3b40d380d0⟩
]

private theorem aPrefixPointWords106_checked : aPrefixPointWords106.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords107 : List CosetSolutionWord := [
  ⟨(22090, 28186, 9), 17, 0x2305ab205a92096281505⟩,
  ⟨(22090, 28186, 11), 17, 0x2401a3314ca2342d404c3⟩,
  ⟨(22096, 21, 0), 17, 0xe1b5430aa030ba2a6c4ad⟩,
  ⟨(22096, 10823, 1), 17, 0x345500c5a70920723d2d⟩,
  ⟨(22096, 10823, 3), 17, 0x400e1808e1834ed2096d⟩,
  ⟨(22096, 10823, 4), 17, 0xc3a847015e5804ea0b951⟩,
  ⟨(22096, 10823, 5), 17, 0xa024276984d5c1280ac68⟩,
  ⟨(22096, 10823, 6), 17, 0xa685a06a04a234aa19da9⟩,
  ⟨(22096, 10823, 7), 17, 0x1441633ac672c1406916d⟩,
  ⟨(22096, 10823, 8), 16, 0x404e03b48d12dab2a203⟩,
  ⟨(22096, 10823, 10), 17, 0xc3a9876018154490511e3⟩,
  ⟨(22096, 15249, 0), 17, 0xe3887138e0221c8f23141⟩,
  ⟨(22096, 15249, 6), 17, 0xa21d4e385a08287013850⟩,
  ⟨(22161, 37308, 1), 17, 0x980510685272010080cd0⟩,
  ⟨(22161, 37308, 5), 17, 0x23383143d0a805a133511⟩,
  ⟨(22161, 37308, 8), 17, 0x14c028834293900804066⟩
]

private theorem aPrefixPointWords107_checked : aPrefixPointWords107.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords108 : List CosetSolutionWord := [
  ⟨(22161, 37308, 9), 17, 0x98350151a00391a36a5a7⟩,
  ⟨(22161, 37308, 11), 16, 0x311a9221a60a46901c46⟩,
  ⟨(22161, 40099, 0), 17, 0x138504435613c0080344b⟩,
  ⟨(22161, 40099, 5), 17, 0x68242b098868152568cd0⟩,
  ⟨(22161, 40099, 9), 17, 0x2506096a628891cb71da6⟩,
  ⟨(22180, 4360, 5), 17, 0x3380e4594100351050524⟩,
  ⟨(22180, 4360, 6), 17, 0x3380e4594100356d390c4⟩,
  ⟨(22180, 4360, 11), 17, 0x3380e4594100352153504⟩,
  ⟨(22180, 17623, 5), 15, 0x284d120aa0406a81888⟩,
  ⟨(22180, 17623, 7), 17, 0xa134482a81019961340eb⟩,
  ⟨(22180, 17623, 8), 17, 0xa1b469140500342621c2b⟩,
  ⟨(22180, 17623, 11), 15, 0x284d120aa0406a82da9⟩,
  ⟨(22180, 19509, 4), 17, 0x336081402d50d41534a7⟩,
  ⟨(22180, 19509, 5), 17, 0x3360809d845354f24151⟩,
  ⟨(22180, 19509, 6), 17, 0x5848909d845354f24151⟩,
  ⟨(22180, 19509, 7), 17, 0x584891402d50d41534a7⟩
]

private theorem aPrefixPointWords108_checked : aPrefixPointWords108.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords109 : List CosetSolutionWord := [
  ⟨(22180, 19509, 9), 17, 0x336080402d380e153467⟩,
  ⟨(22180, 19509, 11), 17, 0x584893b9446a88f24151⟩,
  ⟨(22456, 22962, 0), 17, 0x25b60b706013b8878054e⟩,
  ⟨(22456, 22962, 1), 17, 0x2404861402d509413b4a7⟩,
  ⟨(22456, 22962, 4), 17, 0x24048609d8a811878282e⟩,
  ⟨(22456, 22962, 5), 17, 0x24b60b0402d394e13b467⟩,
  ⟨(22456, 22962, 6), 17, 0x24b60b1402d509413b4a7⟩,
  ⟨(22456, 28777, 3), 17, 0x538ce1488701b5643c0c4⟩,
  ⟨(22456, 28777, 7), 17, 0x3814e55142968970415a9⟩,
  ⟨(22456, 37093, 0), 16, 0x381a058ce2814f032a06⟩,
  ⟨(22456, 37093, 3), 16, 0x381a058ce2814cb2202b⟩,
  ⟨(22456, 37093, 4), 16, 0x381a058ce2814f0490e9⟩,
  ⟨(22456, 37093, 7), 16, 0x381a058ce2814f03ac2b⟩,
  ⟨(22456, 37093, 9), 17, 0x70340b19c502a9a7590e9⟩,
  ⟨(22743, 3036, 6), 17, 0x65111038d04434e12a606⟩,
  ⟨(22743, 3036, 9), 17, 0xa68e043817008da4389a6⟩
]

private theorem aPrefixPointWords109_checked : aPrefixPointWords109.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords110 : List CosetSolutionWord := [
  ⟨(22743, 3036, 11), 17, 0x7240105120a2a60d4c144⟩,
  ⟨(22743, 7947, 6), 17, 0x76960450910095a4501a9⟩,
  ⟨(22743, 7947, 8), 17, 0xa240503920719a0d340e4⟩,
  ⟨(22743, 7947, 9), 17, 0x939170515645b54119a09⟩,
  ⟨(22833, 35835, 3), 17, 0xb2242d205506acab128a8⟩,
  ⟨(22833, 35835, 7), 17, 0x2511a6819cb7062889da9⟩,
  ⟨(22833, 35835, 8), 17, 0x6220905060d0980619c09⟩,
  ⟨(22833, 36556, 8), 16, 0x3402b8342a3104b140a9⟩,
  ⟨(22833, 40084, 0), 17, 0x46916d484f06a06801c6b⟩,
  ⟨(22833, 40084, 3), 17, 0x724010511a712c815c141⟩,
  ⟨(22833, 40084, 4), 17, 0x469c0a0c0498160138a09⟩,
  ⟨(22833, 40084, 6), 17, 0xd50e01514cd0342a1352d⟩,
  ⟨(22833, 40084, 8), 17, 0x90b4e14342b0c04b140a9⟩,
  ⟨(22833, 40084, 11), 17, 0xd2350d305440ac0b140a9⟩,
  ⟨(22881, 38680, 6), 17, 0x2224661c009010ca819a1⟩,
  ⟨(22883, 22420, 0), 17, 0x33481511a903c0d14406⟩
]

private theorem aPrefixPointWords110_checked : aPrefixPointWords110.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords111 : List CosetSolutionWord := [
  ⟨(22883, 22420, 1), 17, 0x140e01395a60a1a90b448⟩,
  ⟨(22883, 22420, 2), 17, 0x2996258cd021a0720103⟩,
  ⟨(22883, 22420, 3), 17, 0x5b481505ab1c46d2bc6b⟩,
  ⟨(22883, 22420, 6), 17, 0x3539634c0ac3b40d380d0⟩,
  ⟨(22883, 22420, 7), 17, 0x585b03b426795e188deb⟩,
  ⟨(22883, 22420, 8), 17, 0x5860d3c08803c0d14406⟩,
  ⟨(22887, 4020, 6), 17, 0xd2b40a1b44919c5019828⟩,
  ⟨(22917, 18457, 1), 17, 0x4509a24154080d09219a9⟩,
  ⟨(22917, 18457, 2), 16, 0x2284d120aa0406a81888⟩,
  ⟨(22917, 18457, 7), 17, 0x29c6d1a4072c04782c29⟩,
  ⟨(22917, 18457, 8), 17, 0x29c6d1a4072c047819a8⟩,
  ⟨(22917, 18457, 11), 16, 0x2284d120aa0406a82da9⟩,
  ⟨(22917, 40009, 0), 17, 0x160a00715402982922204⟩,
  ⟨(22917, 40009, 5), 17, 0x98240d1b0500382a82029⟩,
  ⟨(22917, 40009, 7), 17, 0x104c0044917001c0a0a029⟩,
  ⟨(22917, 40009, 8), 17, 0x82a5a03850258d6124121⟩
]

private theorem aPrefixPointWords111_checked : aPrefixPointWords111.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart13 : List CosetSolutionWord :=
  aPrefixPointWords104 ++
  aPrefixPointWords105 ++
  aPrefixPointWords106 ++
  aPrefixPointWords107 ++
  aPrefixPointWords108 ++
  aPrefixPointWords109 ++
  aPrefixPointWords110 ++
  aPrefixPointWords111

theorem aPrefixPointWordsPart13_checked : aPrefixPointWordsPart13.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart13,
    aPrefixPointWords104_checked,
    aPrefixPointWords105_checked,
    aPrefixPointWords106_checked,
    aPrefixPointWords107_checked,
    aPrefixPointWords108_checked,
    aPrefixPointWords109_checked,
    aPrefixPointWords110_checked,
    aPrefixPointWords111_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
