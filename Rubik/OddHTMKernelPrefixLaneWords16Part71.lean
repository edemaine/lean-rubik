module

public import Rubik.OddHTMKernelPhaseLaneWordsCompact
public import Rubik.OddHTMRoutedPhaseBatches
import Mathlib.Tactic

@[expose] public section

namespace Rubik.Cube.Odd.HTM.PairedBitmap.Routed

open WordCertificate

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

def prefixLaneWordRows16_71 : List SubgroupLaneWordRow := [
  ⟨5440, [
    ⟨(5440, 12694, 0), 14, 0x1244b424591ab8182d⟩, ⟨(5440, 12694, 1), 14, 0x10d485b0311ab8182d⟩, ⟨(5440, 12694, 2), 15, 0x188d0912481c290a029⟩,
    ⟨(5440, 12694, 3), 15, 0x1a04690c44b5305120b⟩, ⟨(5440, 12694, 4), 14, 0x124405b0311ab8182d⟩, ⟨(5440, 12694, 5), 14, 0x1244b424591a60ac2d⟩,
    ⟨(5440, 12694, 6), 15, 0x188d0910d229a80a5a8⟩, ⟨(5440, 12694, 7), 14, 0x10d485b0311a60ac2d⟩, ⟨(5440, 12694, 8), 14, 0x10d44024334268182d⟩,
    ⟨(5440, 12694, 9), 15, 0x188d09124828886a1a8⟩, ⟨(5440, 12694, 10), 15, 0x1a080c08709a09804c4⟩, ⟨(5440, 12694, 11), 15, 0x1950491b05c08b0ac2d⟩,
    ⟨(5440, 22150, 0), 14, 0x1645c024492096a030⟩, ⟨(5440, 22150, 1), 15, 0x182d09e014916d49101⟩, ⟨(5440, 22150, 2), 14, 0xd0585b0412080a430⟩,
    ⟨(5440, 22150, 3), 15, 0x182d09e01434cd43521⟩, ⟨(5440, 22150, 4), 15, 0x1830505b05c02882da6⟩, ⟨(5440, 22150, 5), 15, 0x182d09e01435614b521⟩,
    ⟨(5440, 22150, 6), 14, 0x1645c024492080a430⟩, ⟨(5440, 22150, 7), 15, 0x182d09e01434cd49101⟩, ⟨(5440, 22150, 8), 14, 0xd033424440286a030⟩,
    ⟨(5440, 22150, 9), 14, 0x164305b0412096a030⟩, ⟨(5440, 22150, 10), 14, 0xd0585b0412096a030⟩, ⟨(5440, 22150, 11), 15, 0x182d0a9a4484c14b521⟩
  ], #v[0, ((1 <<< 12694) ||| (1 <<< 22150)), ((1 <<< 12694) ||| (1 <<< 22150)), 0, ((1 <<< 12694) ||| (1 <<< 22150)), 0, ((1 <<< 12694) ||| (1 <<< 22150)), 0, 0, ((1 <<< 12694) ||| (1 <<< 22150)), 0, ((1 <<< 12694) ||| (1 <<< 22150)), ((1 <<< 12694) ||| (1 <<< 22150)), 0, 0, ((1 <<< 12694) ||| (1 <<< 22150)), 0, ((1 <<< 12694) ||| (1 <<< 22150)), ((1 <<< 12694) ||| (1 <<< 22150)), 0, 0, ((1 <<< 12694) ||| (1 <<< 22150)), 0, ((1 <<< 12694) ||| (1 <<< 22150))]⟩
]

private theorem prefixLaneWordRows16_71_checked : prefixLaneWordRows16_71.all (SubgroupLaneWordRow.checkCompact 16) = true := by
  decide +kernel

theorem prefixLaneWordRows16_71_sound : ∀ c, RawLaneSound 16 c (savedLaneWordRows prefixLaneWordRows16_71 c) :=
  savedLaneWordRows_sound_compact prefixLaneWordRows16_71_checked

end Rubik.Cube.Odd.HTM.PairedBitmap.Routed
