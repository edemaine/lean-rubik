"""Generate a stage's data, bounded checks, and proof in dependency order.

Use checkpoint files from coverage.cpp and the atomic bank from switches.cpp.
The output directory serves as a Lean source and import root. Generate stages
in decreasing order, starting at 38. Each invocation prints the modules to
compile, one per line. Run through `lake env` with `--lean lean` to compile
them in separate processes. The stage 1 proof exports `firstCover`.

Each check imports the preceding checkpoint's data, plus the current part.
Stage proofs keep their own checks and the preceding stage's proof private,
so later stages need neither the previous checks nor older checkpoint data.
"""

import argparse
from array import array
from bisect import bisect_left
from contextlib import ExitStack, redirect_stdout
from io import StringIO
from mmap import ACCESS_READ, mmap
import os
from pathlib import Path
from struct import iter_unpack
import subprocess
import sys

from checkpoints import compact_mask
from windows import FULL, bitmap, first_masks, open_rows


HEADER = """open Rubik.Cube.Slotnet59
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Rubik.Cube.Slotnet59.Generated
"""


def write_module(directory, name, imports, body, *, private_imports=(), expose=False):
    with (directory / f"{name}.lean").open("x", encoding="utf-8", newline="\n") as output:
        output.write("module\n\n")
        for dependency in imports:
            output.write(f"public import {dependency}\n")
        for dependency in private_imports:
            output.write(f"import {dependency}\n")
        scope = "@[expose] public section" if expose else "public section"
        output.write(f"\n{scope}\n\n{HEADER}\n{body}\nend Rubik.Cube.Slotnet59.Generated\n")
    print(name)


def read_sparse(directory, stage, masks):
    columns = {mask: index for index, mask in enumerate(
        mask for mask in range(1 << 16) if mask.bit_count() == 8
    )}
    rows = {}
    with (directory / f"{stage}.positions").open("rb") as file:
        with mmap(file.fileno(), 0, access=ACCESS_READ) as positions:
            for (position,) in iter_unpack("<Q", positions):
                a = position & ((1 << 24) - 1)
                b = position >> 24
                rank = bisect_left(masks, a)
                col = columns[compact_mask(a, b)]
                rows[rank] = rows.get(rank, 0) | (1 << col)
    return rows


def lean_bitmap(bits):
    if bits == FULL:
        return "fullBitmap"
    if bits.bit_count() > 12:
        return f"0x{bits:x}"
    if not bits:
        return "0"
    indices = []
    while bits:
        bit = bits & -bits
        indices.append(str(bit.bit_length() - 1))
        bits ^= bit
    return f"bitmapFromIndices [{', '.join(indices)}]"


def joins(entries, name, declare):
    """Link ordered subtrees, importing their already checked descendants."""
    if not entries:
        raise ValueError("checkpoint tree is empty")
    if len(entries) == 1:
        return entries[0][1]
    mid = len(entries) // 2
    left = joins(entries[:mid], f"{name}Left", declare)
    right = joins(entries[mid:], f"{name}Right", declare)
    declare(name, entries[mid][0], left, right)
    return name


def emit_stage(directory, snapshots, stage, bank, width, per_part):
    masks = array("I", first_masks())
    prefix = f"Slotnet59Stage{stage:02}"
    prev = f"Slotnet59Stage{stage + 1:02}"
    name = f"s{stage}"
    previous = f"s{stage + 1}Rows"
    after = "readRow targetRows" if stage == 38 else f"{previous}.bitmap ∘ rowOrdinal"
    context_imports = ["Rubik.Slotnet59RankBlocks", "Rubik.Slotnet59PackedCheckpoints",
                       "Rubik.Slotnet59AtomicPicker", bank]
    if stage < 38:
        context_imports.append(f"{prev}Data")
    context = f"{prefix}Context"
    write_module(directory, context, context_imports, f"""
def {name}Picker : SwitchPicker := atomicPicker (libraryPicker verifiedBankLookup)
def {name}After : BitVec 24 → Nat := {after}
def {name}Stage : Rubik.Cube.OneTurnStage := firstStages[{stage - 1}]'(by decide)
""", expose=True)
    if stage == 1:
        emit_final(directory, prefix, context, prev, len(masks), width, per_part)
        return
    check = f"{name}Picker {name}After {name}Stage"
    data_modules = []
    check_modules = []
    parts = []

    def declare_node(data, proofs, node, cut, left, right, private=False):
        data.append(f"def {node} : RankBlocks := .branch {cut} {left} {right}")
        visibility = "private " if private else ""
        proofs.append(f"""{visibility}theorem {node}Checked : {node}.check {check} = true :=
  RankBlocks.check_branch {check} {cut} {left} {right} {left}Checked {right}Checked""")

    with ExitStack() as stack:
        if stage > 15:
            sparse = read_sparse(snapshots, stage, masks)
            read = lambda i: sparse.get(i, 0)
            starts = sorted({i // width * width for i in sparse})
        else:
            source = open_rows(stack, snapshots, stage, len(masks))
            read = lambda i: bitmap(source, i)
            starts = range(0, len(masks), width)
        for offset in range(0, len(starts), per_part):
            data, proofs, blocks = [], [], []
            part = f"{name}Part{offset // per_part}"
            for start in starts[offset:offset + per_part]:
                rows = [read(i) for i in range(start, min(start + width, len(masks)))]
                if not any(rows):
                    continue
                block = f"{name}Block{start}"
                values = ",\n    ".join(lean_bitmap(bits) for bits in rows)
                data.append(f"def {block} : RankBlocks := .leaf ⟨{start}, #[{values}]⟩")
                proofs.append(f"""theorem {block}Checked : {block}.check {check} = true := by
  decide +kernel""")
                blocks.append((start, block))
            if not blocks:
                continue
            root = joins(blocks, part, lambda *node: declare_node(data, proofs, *node))
            part_module = f"{prefix}DataPart{offset // per_part}"
            check_module = f"{prefix}Check{offset // per_part}"
            write_module(directory, part_module, ["Rubik.Slotnet59RankBlocks"], "\n\n".join(data),
                         expose=True)
            write_module(directory, check_module, [part_module, context], "\n\n".join(proofs))
            data_modules.append(part_module)
            check_modules.append(check_module)
            parts.append((blocks[0][0], root))
    data, proofs = [], []
    root = joins(parts, f"{name}Tree", lambda *node: declare_node(data, proofs, *node, private=True))
    data.append(f"def {name}Rows : RankBlocks := {root}")
    write_module(directory, f"{prefix}Data", data_modules, "\n\n".join(data), expose=True)
    proof_imports = [*check_modules]
    sound = "targetBitmap_sound"
    if stage < 38:
        proof_imports.append(f"{prev}Proof")
        sound = f"s{stage + 1}Sound"
    proofs.append(f"""theorem {name}Sound : BitmapSound ({name}Rows.bitmap ∘ rowOrdinal)
    (firstStages.drop {stage - 1}) := by
  change BitmapSound ({name}Rows.bitmap ∘ rowOrdinal) ({name}Stage :: firstStages.drop {stage})
  exact RankBlocks.sound {check} _ {name}Rows {sound} {root}Checked

#print axioms {name}Sound""")
    write_module(directory, f"{prefix}Proof", [f"{prefix}Data"], "\n\n".join(proofs),
                 private_imports=proof_imports)


def emit_final(directory, prefix, context, prev, row_count, width, per_part):
    blocks = (row_count + width - 1) // width
    test = "s1Window"
    common_check = (f"checkWindow s1Picker (fun _ => fullBitmap) s1After s1Stage"
                    f" ({width} * index) {width}")
    shared = f"{prefix}Window"
    write_module(directory, shared, [context],
                 f"def {test} (index : Nat) : Prop := {common_check} = true", expose=True)

    def declare_node(proofs, node, _cut, left, right, private=False):
        visibility = "private " if private else ""
        proofs.append(f"""{visibility}theorem {node} : WindowChecks {test} _ _ :=
  WindowChecks.append {left} {right}""")

    check_modules, parts = [], []
    for start in range(0, blocks, per_part):
        entries, proofs = [], []
        part = f"s1Part{start}"
        for i in range(start, min(start + per_part, blocks)):
            leaf = f"s1Block{i}"
            proofs.append(f"""theorem {leaf} : WindowChecks {test} {i} {i + 1} :=
  WindowChecks.single (test := {test}) (i := {i}) (by
    unfold {test}
    decide +kernel)""")
            entries.append((i, leaf))
        root = joins(entries, part, lambda *node: declare_node(proofs, *node))
        check_module = f"{prefix}Check{start}"
        write_module(directory, check_module, [shared], "\n\n".join(proofs))
        check_modules.append(check_module)
        parts.append((start, root))
    proofs = []
    root = joins(parts, "s1Tree", lambda *node: declare_node(proofs, *node, private=True))
    proofs.append(f"""theorem firstCover : FirstCover := by
  apply firstCover_of_fullBitmap
  change BitmapSound ((fun _ => fullBitmap) ∘ rowOrdinal) (s1Stage :: firstStages.drop 1)
  apply checkWindows_sound s1Picker (fun _ => fullBitmap) s1After s1Stage _ {width} {blocks}
    (by decide) s2Sound
  intro i hi
  exact {root} i (Nat.zero_le i) hi

#print axioms firstCover""")
    write_module(directory, f"{prefix}Proof", ["Rubik.Slotnet59First"], "\n\n".join(proofs),
                 private_imports=[f"{prev}Proof", *check_modules])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshots", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("bank")
    parser.add_argument("stage", type=int, choices=range(1, 39))
    parser.add_argument("--window-rows", type=int, default=32)
    parser.add_argument("--windows-per-module", type=int, default=128)
    parser.add_argument("--through", type=int, help="last stage to generate, counting down")
    parser.add_argument("--lean", help="compile each generated module with this Lean executable")
    args = parser.parse_args()
    if args.window_rows <= 0 or args.windows_per_module <= 0:
        parser.error("window and module sizes must be positive")
    last = args.stage if args.through is None else args.through
    if not 1 <= last <= args.stage:
        parser.error("--through must be between 1 and the starting stage")
    args.output.mkdir(parents=True, exist_ok=True)
    output = args.output.resolve()
    env = os.environ.copy()
    roots = [str(output)]
    if "LEAN_PATH" in env:
        roots.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(roots)
    env.setdefault("LEAN_NUM_THREADS", "1")
    for stage in range(args.stage, last - 1, -1):
        modules = StringIO()
        with redirect_stdout(modules):
            emit_stage(output, args.snapshots, stage, args.bank, args.window_rows,
                       args.windows_per_module)
        names = modules.getvalue()
        print(names, end="", flush=True)
        if args.lean:
            for name in names.splitlines():
                print(f"Checking {name}", file=sys.stderr, flush=True)
                source = output / f"{name}.lean"
                target = output / f"{name}.olean"
                subprocess.run([args.lean, f"--root={output}", "-DautoImplicit=false",
                                "-o", target, source], env=env, check=True)


if __name__ == "__main__":
    main()
