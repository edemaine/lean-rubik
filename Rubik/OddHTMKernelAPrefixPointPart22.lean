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

def aPrefixPointWords176 : List CosetSolutionWord := [
  ⟨(37208, 12551, 0), 17, 0xa240503920719a0d33541⟩,
  ⟨(37208, 12551, 1), 17, 0x2405a8205ab6c5112396e⟩,
  ⟨(37208, 12551, 3), 17, 0x72344d511aa1ae0d5c144⟩,
  ⟨(37208, 12551, 4), 17, 0x2440898348b6c5310b8ce⟩,
  ⟨(37208, 12551, 5), 17, 0xd3a88d19c0b11c7019a09⟩,
  ⟨(37208, 12551, 6), 17, 0x233c8c4390a692043410c⟩,
  ⟨(37208, 12551, 7), 17, 0x100410158e05306098204b⟩,
  ⟨(37208, 12551, 8), 17, 0xa24050392071ac815c0e1⟩,
  ⟨(37208, 12551, 10), 16, 0x79da77a02822061705c7⟩,
  ⟨(37208, 12551, 11), 17, 0x72344d511aa19881334e4⟩,
  ⟨(37208, 17458, 0), 17, 0x7240105120a2a60d4b4e1⟩,
  ⟨(37208, 17458, 2), 17, 0x585ab205a86bd6f2310c⟩,
  ⟨(37208, 17458, 3), 17, 0xa2340d391a72a20d440e4⟩,
  ⟨(37208, 17458, 4), 17, 0xd51c8d2a848028b02a606⟩,
  ⟨(37208, 17458, 5), 17, 0x5c086834886bccf0b12c⟩,
  ⟨(37208, 17458, 7), 16, 0x8a9aa8ac2b22ca16058a⟩
]

private theorem aPrefixPointWords176_checked : aPrefixPointWords176.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords177 : List CosetSolutionWord := [
  ⟨(37208, 17458, 8), 17, 0xa2340d391a72a4814b544⟩,
  ⟨(37208, 17458, 9), 17, 0x4c48e5b0eb692044c16e⟩,
  ⟨(37208, 17458, 10), 17, 0x1014161416034860682c08⟩,
  ⟨(37208, 17458, 11), 17, 0x7240105120a2a08144141⟩,
  ⟨(37208, 17467, 0), 17, 0x780da4501102c0e4515a6⟩,
  ⟨(37208, 17467, 2), 17, 0xd5060a1282d1220d43541⟩,
  ⟨(37208, 17467, 4), 17, 0x10385a711c301260d4c144⟩,
  ⟨(37208, 17467, 5), 17, 0x25b629885c671c2430608⟩,
  ⟨(37208, 17467, 6), 17, 0xb22da068e0869a072c0c1⟩,
  ⟨(37208, 17467, 7), 17, 0xd5060a1282d124814c0e1⟩,
  ⟨(37327, 2253, 3), 17, 0x43b600689466c0460a40b⟩,
  ⟨(37327, 2253, 6), 17, 0xe230510b8c43382a6ac86⟩,
  ⟨(37327, 2253, 7), 17, 0x341140384c50202a23501⟩,
  ⟨(37327, 31942, 0), 16, 0x49510028291186a43561⟩,
  ⟨(37327, 31942, 2), 17, 0x3484e55116710d1050521⟩,
  ⟨(37327, 31942, 7), 17, 0x92a2005052230d645b568⟩
]

private theorem aPrefixPointWords177_checked : aPrefixPointWords177.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords178 : List CosetSolutionWord := [
  ⟨(37327, 31942, 9), 17, 0xd126072ac67034103b60b⟩,
  ⟨(37884, 722, 8), 17, 0x11130711b0510b424785e0⟩,
  ⟨(37884, 8872, 0), 17, 0x2535e5786237b56181c8d⟩,
  ⟨(37884, 8872, 2), 17, 0x26a98071182619b0240f0⟩,
  ⟨(37884, 8872, 3), 17, 0x253202611c06410469c8d⟩,
  ⟨(37884, 8872, 6), 17, 0x441121541a81c0872986b⟩,
  ⟨(37884, 8872, 10), 17, 0x35340b128a90360b09e04⟩,
  ⟨(37884, 14492, 0), 17, 0x82cb11b4af198304b4e4⟩,
  ⟨(37884, 14492, 4), 17, 0xd1ada0402061202969830⟩,
  ⟨(37884, 14492, 5), 17, 0x53b46929c6b119a43b604⟩,
  ⟨(37884, 14492, 6), 17, 0xb6a4046a44a08cf011d70⟩,
  ⟨(37884, 14492, 9), 17, 0x82a2b79188634303342a⟩,
  ⟨(37884, 14492, 10), 17, 0x60a404820a7684e568930⟩,
  ⟨(37884, 14492, 11), 17, 0x81c490404b0342621da7⟩,
  ⟨(37884, 20132, 2), 17, 0x26a980711826188d3848d⟩,
  ⟨(37895, 5887, 6), 17, 0x5b57054081799c78a188⟩
]

private theorem aPrefixPointWords178_checked : aPrefixPointWords178.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords179 : List CosetSolutionWord := [
  ⟨(37895, 5887, 8), 17, 0x2511a8205a1721817ae27⟩,
  ⟨(37895, 5887, 9), 17, 0x49110690e12a40a1ac46⟩,
  ⟨(38340, 25415, 1), 17, 0x103952d3ac281b504485a9⟩,
  ⟨(38340, 25415, 3), 17, 0xa2c0aa1a84911c6d12da9⟩,
  ⟨(38340, 25415, 6), 17, 0x49208206060950568962⟩,
  ⟨(38340, 25415, 8), 17, 0x103952d3ac281b530405a9⟩,
  ⟨(38340, 25415, 9), 17, 0x43489206060950568962⟩,
  ⟨(38340, 25415, 10), 17, 0xa2c0aa1a84911c6d11888⟩,
  ⟨(38340, 25415, 11), 17, 0x58e00488e90c09059120⟩,
  ⟨(38351, 2868, 0), 17, 0x33481391a61444d03c46⟩,
  ⟨(38351, 2868, 1), 17, 0x612081311004406b1b607⟩,
  ⟨(38351, 2868, 2), 16, 0xacc3309700ae0a09522⟩,
  ⟨(38351, 2868, 3), 17, 0x5b481385a82bcad1c4ab⟩,
  ⟨(38351, 2868, 5), 17, 0x148d44534061a429240cd⟩,
  ⟨(38351, 2868, 7), 17, 0x3120d5348b781e4889e6⟩,
  ⟨(38351, 2868, 8), 17, 0x5860d5408b1444d03c46⟩
]

private theorem aPrefixPointWords179_checked : aPrefixPointWords179.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords180 : List CosetSolutionWord := [
  ⟨(38351, 2868, 9), 17, 0x81322a8914530c2f32c80⟩,
  ⟨(38351, 2868, 11), 17, 0x33481386092b8b01b0a6⟩,
  ⟨(38666, 2541, 3), 17, 0x82ada26ac6611a043408a⟩,
  ⟨(38666, 19940, 11), 17, 0x1041603041425206259142⟩,
  ⟨(38666, 20224, 3), 17, 0x61a600824a8021a44348a⟩,
  ⟨(38666, 31073, 8), 17, 0xd30da513540518a049140⟩,
  ⟨(38682, 4821, 8), 17, 0x10328b01820a11862484e2⟩,
  ⟨(38682, 18241, 0), 17, 0x10305a5680cd299aa6a5a9⟩,
  ⟨(38682, 25944, 0), 17, 0x10485a36892d1a5a7699a6⟩,
  ⟨(38682, 30352, 11), 17, 0xd4286d289aa020a0584e0⟩,
  ⟨(38868, 20371, 0), 17, 0x244081392080381013008⟩,
  ⟨(38868, 20371, 1), 17, 0x24120d540896098470188⟩,
  ⟨(38868, 20371, 3), 17, 0x24c081386061b0702b869⟩,
  ⟨(38868, 20371, 5), 17, 0x603dca711434142c42482⟩,
  ⟨(38868, 20371, 7), 17, 0x801881410c2334a92c1a7⟩,
  ⟨(38868, 20371, 8), 17, 0x244081385ab1c46d2bc68⟩
]

private theorem aPrefixPointWords180_checked : aPrefixPointWords180.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords181 : List CosetSolutionWord := [
  ⟨(38868, 20371, 9), 17, 0x159544540482ac2b23510⟩,
  ⟨(38868, 20371, 10), 16, 0xa5054012d0a5aa08d60⟩,
  ⟨(38868, 20371, 11), 17, 0x24860d534890381013008⟩,
  ⟨(38879, 3590, 2), 17, 0xa1b46a2a80b01cb002086⟩,
  ⟨(38879, 3590, 3), 17, 0xa1b46a2a80b01cb00260b⟩,
  ⟨(38879, 3590, 4), 17, 0x2591a6205a808cc380120⟩,
  ⟨(38879, 3590, 5), 17, 0x23408b205a808cc380120⟩,
  ⟨(38879, 3590, 7), 17, 0xd38d703a4262c0c45860b⟩,
  ⟨(38879, 3590, 8), 17, 0x2495a2580eb0b48d49162⟩,
  ⟨(38879, 3590, 11), 17, 0xd38d703a4262c16d3060b⟩,
  ⟨(38937, 18455, 4), 17, 0x61240d4096121dab24067⟩,
  ⟨(38937, 18455, 10), 17, 0x62b4c450d243090d32da6⟩,
  ⟨(39030, 7416, 4), 17, 0x70341019a07124b038965⟩,
  ⟨(39030, 7416, 6), 17, 0x405eb221813454c0b48f⟩,
  ⟨(39030, 7416, 7), 17, 0x28208d3360041543300d0⟩,
  ⟨(39030, 7416, 8), 17, 0x682ce3381471ada55206b⟩
]

private theorem aPrefixPointWords181_checked : aPrefixPointWords181.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords182 : List CosetSolutionWord := [
  ⟨(39030, 7416, 9), 17, 0x1123c0e0c504444276a428⟩,
  ⟨(39030, 36336, 4), 17, 0x450da36981022c2a818ab⟩,
  ⟨(39030, 36336, 7), 17, 0x713470300e53810d4b430⟩,
  ⟨(39030, 36336, 8), 17, 0x121c50124a70346769a08⟩,
  ⟨(39030, 36336, 9), 16, 0x3c04a809101a4862b4d0⟩,
  ⟨(39030, 36336, 11), 17, 0x22a8701a00a2b44a6ae09⟩,
  ⟨(39266, 3141, 0), 17, 0x68244b13469298274c144⟩,
  ⟨(39266, 3141, 8), 17, 0x4544f10a82e23826281a2⟩,
  ⟨(39266, 19337, 3), 17, 0x8022096912d50964121a8⟩,
  ⟨(39266, 19337, 4), 17, 0x8024286912d38d630a429⟩,
  ⟨(39266, 19337, 9), 17, 0x9020298111050cc30a028⟩,
  ⟨(39266, 19340, 0), 17, 0x82c8b0ac878396f3c52c⟩,
  ⟨(39266, 19340, 2), 17, 0x82c866982a8396f3c52c⟩,
  ⟨(39266, 19340, 3), 17, 0x71340d028a668d6441606⟩,
  ⟨(39266, 19340, 5), 17, 0x6adab218276bcce53111⟩,
  ⟨(39266, 19340, 6), 17, 0x81a0622c2a8396f3c52c⟩
]

private theorem aPrefixPointWords182_checked : aPrefixPointWords182.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWords183 : List CosetSolutionWord := [
  ⟨(39266, 19340, 7), 17, 0x6988b82c276bcce53111⟩,
  ⟨(39266, 19340, 8), 17, 0x81a0b6982a8396f3c52c⟩,
  ⟨(39266, 25244, 2), 17, 0x82ada26ac660054122486⟩,
  ⟨(39266, 25244, 3), 17, 0x86ac09040ab1a0275b541⟩,
  ⟨(39266, 25244, 7), 17, 0x929a028186b004e12208b⟩,
  ⟨(39266, 25244, 11), 16, 0x435604820558d014c0e1⟩,
  ⟨(39266, 30352, 0), 17, 0x33a84b1b40812c246a08b⟩,
  ⟨(39266, 30352, 5), 17, 0x821a0b2402a120a704029⟩,
  ⟨(39266, 30352, 6), 17, 0x922da623427124aa03428⟩,
  ⟨(39266, 35372, 11), 17, 0x80088034460214469a06⟩,
  ⟨(39268, 7384, 1), 17, 0x33b4a619c082b60622a01⟩,
  ⟨(39268, 7384, 7), 17, 0x53b44e2c06c2c08b0b54d⟩,
  ⟨(39268, 18404, 1), 17, 0x24060a6856412c6a024a6⟩,
  ⟨(39268, 18404, 4), 17, 0xd0a081535034c0a81ac66⟩,
  ⟨(39268, 18404, 5), 17, 0x24c08a234c412c6a024a6⟩,
  ⟨(39268, 18404, 11), 17, 0x8501445892d4408709c66⟩
]

private theorem aPrefixPointWords183_checked : aPrefixPointWords183.all (CosetSolutionWord.check [2] 17) = true := by
  decide +kernel

def aPrefixPointWordsPart22 : List CosetSolutionWord :=
  aPrefixPointWords176 ++
  aPrefixPointWords177 ++
  aPrefixPointWords178 ++
  aPrefixPointWords179 ++
  aPrefixPointWords180 ++
  aPrefixPointWords181 ++
  aPrefixPointWords182 ++
  aPrefixPointWords183

theorem aPrefixPointWordsPart22_checked : aPrefixPointWordsPart22.all (CosetSolutionWord.check [2] 17) = true := by
  simp only [List.all_append, Bool.and_self, aPrefixPointWordsPart22,
    aPrefixPointWords176_checked,
    aPrefixPointWords177_checked,
    aPrefixPointWords178_checked,
    aPrefixPointWords179_checked,
    aPrefixPointWords180_checked,
    aPrefixPointWords181_checked,
    aPrefixPointWords182_checked,
    aPrefixPointWords183_checked]

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
