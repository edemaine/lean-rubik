"""Generate kernel checks of the backward palette occurrence columns.

Run from the repository root. Pass --verify to build the emitted modules.
Repeated rows in continuation-word order carry the multiplicities. Each
stage only copies and appends entire columns.
"""

import argparse
import os
from pathlib import Path
import subprocess

from generate import network_options
from moment_atlas import literal


MODULE = "Rubik.Slotnet61PaletteColumnCertificate"
NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.PaletteColumnCertificate"
WIRES = 24
SEEDS = (23, 86, 106, 149, 169, 232)


def pull_columns(columns, swaps):
    moved = columns.copy()
    for a, b in reversed(swaps):
        moved[a], moved[b] = moved[b], moved[a]
        moved[a + WIRES], moved[b + WIRES] = moved[b + WIRES], moved[a + WIRES]
    return moved


def emit_checkpoint(folder, output, stage, width, columns):
    packet = output / f"Stage{stage:02}.bin"
    bytes_per_column = (width + 7) // 8
    with packet.open("wb") as out:
        for column in columns:
            out.write(column.to_bytes(bytes_per_column, byteorder="little"))

    import_prev = f"public import {MODULE}.Stage{stage + 1:02}\n" if stage < WIRES else ""
    source = f"""module

public import Rubik.Slotnet61LookaheadPaletteColumns
{import_prev}import Rubik.Slotnet61LookaheadPacket

public section
namespace {NAMESPACE}
open Network

set_option maxHeartbeats 0
set_option maxRecDepth 32768

@[expose] def columns{stage:02} : List Nat :=
  {literal(packet, width, 2 * WIRES)}

@[expose] def column{stage:02} (color : Bool) (wire : Fin 24) : Nat :=
  columns{stage:02}[color.toNat * 24 + wire.val]?.getD 0
"""
    if stage == WIRES:
        source += f"""
theorem column{stage:02}_sound (color : Bool) (wire : Fin 24) :
    column{stage:02} color wire = paletteColumn color (split24.drop {stage}) wire := by
  revert color wire
  decide +kernel
"""
    else:
        source += f"""
private theorem checked (color : Bool) (wire : Fin 24) :
    column{stage:02} color wire = appendBitmap {width // 2}
      (column{stage + 1:02} color (wirePermutation (split24[{stage}] false) wire))
      (column{stage + 1:02} color (wirePermutation (split24[{stage}] true) wire)) := by
  revert color wire
  decide +kernel

theorem column{stage:02}_sound (color : Bool) (wire : Fin 24) :
    column{stage:02} color wire = paletteColumn color (split24.drop {stage}) wire := by
  rw [checked, column{stage + 1:02}_sound, column{stage + 1:02}_sound]
  change _ = paletteColumn color (split24[{stage}] :: split24.drop {stage + 1}) wire
  rw [paletteColumn_cons]
  rfl
"""
    (folder / f"Stage{stage:02}.lean").write_text(
        source + f"\nend {NAMESPACE}\n", encoding="utf-8", newline="\n"
    )


def emit_assembly(folder, stage, width):
    depth = width.bit_length()
    source = f"""module

public import {MODULE}.Stage{stage:02}
public import Rubik.Slotnet61LookaheadPaletteColumnCounts

public section
namespace {NAMESPACE}
open Network TwoOptionNetwork

/-- The certified columns give the exact bad continuation count at the cut. -/
theorem counts_sound (x : PaletteState) :
    countSetBitsSparse {depth} {width} (paletteMatchBitmap {width} column{stage:02} x) =
      continuationCount firstPaletteTerminal ((split24.drop {stage}).map paletteStep) x := by
  rw [countSetBitsSparse_eq]
  exact paletteCountFromColumns _ _ column{stage:02}_sound x

theorem counts_words (input : Fin 24 → Color) :
    ∃ words : Finset (List Bool),
      (∀ word, word ∈ words ↔ word.length = (split24.drop {stage}).length ∧
        firstPaletteTerminal
          (firstPaletteState (eval colorSwap (chosenSwaps (split24.drop {stage}) word) input)) = true) ∧
      words.card = countSetBitsSparse {depth} {width} (paletteMatchBitmap {width} column{stage:02}
        (firstPaletteState input)) := by
  simp only [countSetBitsSparse_eq]
  exact paletteColumn_counts_words _ _ column{stage:02}_sound input
"""
    if stage == 2:
        source += f"""
/-- Query either label of stage two separately. -/
theorem labelCounts_sound (label : Bool) (x : PaletteState) :
    countSetBitsSparse {depth - 1} {width // 2} (paletteMatchBitmap {width // 2} column03
      (paletteStep split24[2] label x)) =
      continuationCount firstPaletteTerminal ((split24.drop 3).map paletteStep)
        (paletteStep split24[2] label x) := by
  rw [countSetBitsSparse_eq]
  exact paletteCountFromColumns _ _ column03_sound _
"""
    audit = "\n#print axioms counts_sound\n#print axioms counts_words\n"
    if stage == 2:
        audit += "#print axioms labelCounts_sound\n"
    (folder / "Checked.lean").write_text(
        source + audit + f"\nend {NAMESPACE}\n", encoding="utf-8", newline="\n"
    )


def verify(root, folder, first):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(
        ["lake", "build", "+Rubik.Slotnet61LookaheadPaletteColumnCounts:olean",
         "+Rubik.Slotnet61LookaheadPacket:olean"], env=env, check=True
    )
    library = Path(".lake/build/lib/lean") / folder.relative_to(root)
    library.mkdir(parents=True, exist_ok=True)
    for name in [*(f"Stage{j:02}" for j in range(WIRES, first - 1, -1)), "Checked"]:
        print(f"Checking {name}", flush=True)
        subprocess.run(
            ["lake", "env", "lean", "-DautoImplicit=false", "-M7200", f"--root={root.resolve()}",
             "-o", str((library / f"{name}.olean").resolve()), str((folder / f"{name}.lean").resolve())],
            env=env, check=True
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--first-stage", type=int, choices=range(2, WIRES + 1), default=2)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    folder = args.output / "Rubik" / "Slotnet61PaletteColumnCertificate"
    folder.mkdir(parents=True, exist_ok=True)
    network = network_options()["split24"]
    width = len(SEEDS)
    columns = [sum(1 << i for i, seed in enumerate(masks) if seed >> wire & 1)
               for masks in ((255,) * width, SEEDS) for wire in range(WIRES)]
    emit_checkpoint(folder, args.output, WIRES, width, columns)
    for stage in range(WIRES - 1, args.first_stage - 1, -1):
        off, on = (pull_columns(columns, swaps) for swaps in network[stage])
        columns = [low | high << width for low, high in zip(off, on, strict=True)]
        width *= 2
        emit_checkpoint(folder, args.output, stage, width, columns)
    emit_assembly(folder, args.first_stage, width)
    if args.verify:
        verify(args.output, folder, args.first_stage)


if __name__ == "__main__":
    main()
