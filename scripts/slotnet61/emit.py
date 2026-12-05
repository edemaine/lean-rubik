"""Emit the small Lean modules which import and verify the route packets."""

import argparse
from pathlib import Path


def module_path(phase, index):
    return Path("Rubik", f"Slotnet61Certificate{phase}", f"Packet{index:02}.lean")


def emit(inputs, output, selected_phase=None):
    modules = []
    for phase, length, size, check in [(24, 31, 735471, "first"), (16, 30, 900900, "second")]:
        if selected_phase and phase != selected_phase:
            continue
        for index in range(70):
            packet = inputs / f"{phase}-{index:02}.bin"
            if not packet.is_file():
                raise FileNotFoundError(packet)
            module = module_path(phase, index)
            file = output / module
            file.parent.mkdir(parents=True, exist_ok=True)
            namespace = f"Rubik.Cube.Slotnet61.Lookahead.Certificate{phase}.Packet{index:02}"
            flags = ["fun i => i < 2", "fun i => i == 0"]
            if phase == 16:
                flags.append("fun i => i == 2")
            checks = "\n\n".join(
                f"""private theorem plane{i} :
    runPacked {check}PacketSize {check}PacketStages acts ({check}Initial {index} ({flag})) =
      targetPlanes {check}PacketSize (({flag}) ∘ {check}PacketTarget) := by
  rw [← runPackedStrict_eq]
  decide +kernel"""
                for i, flag in enumerate(flags)
            )
            checks_used = " ".join(f"plane{i}" for i in range(len(flags)))
            file.write_text(f"""module

public import Rubik.Slotnet61LookaheadPacket
import Rubik.Slotnet61LookaheadReplay
meta import Rubik.Slotnet61LookaheadPacket

@[expose] public section

namespace {namespace}

set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def acts : List Nat := choice_packet% "{packet.as_posix()}" {size} {length}

{checks}

theorem valid : {check}PacketCheck {index} acts = true := by
  exact {check}PacketCheck_intro (j := {index}) (acts := acts) rfl {checks_used}

end {namespace}
""", encoding="utf-8", newline="\n")
            modules.append(module)
    return modules


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--phase", type=int, choices=(24, 16))
    args = parser.parse_args()
    for path in emit(args.inputs, args.output, args.phase):
        print(path.as_posix())


if __name__ == "__main__":
    main()
