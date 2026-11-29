"""Generate a stage's data, bounded checks, and proof in dependency order.

Use checkpoint files from coverage.cpp and the atomic bank from switches.cpp.
The output directory serves as a Lean source and import root. Generate stages
in decreasing order, starting at 38. Each invocation prints the modules to
compile, one per line. Run through `lake env` with `--lean lean` to compile
them in separate processes. Stage 1 exports `firstCover` and the two cube bounds.

Each check imports the preceding checkpoint's data, plus the current part.
Stage proofs keep their own checks and the preceding stage's proof private,
so later stages need neither the previous checks nor older checkpoint data.
"""

import argparse
from array import array
from bisect import bisect_left
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import ExitStack, redirect_stdout
from functools import partial
from io import StringIO
from itertools import accumulate, islice
from mmap import ACCESS_READ, mmap
import os
from pathlib import Path
from struct import iter_unpack
import subprocess
import sys
from threading import Condition, Lock

from checkpoints import compact_mask
from point_index import read_permutations, successor_hints
from windows import FULL, bitmap, first_masks, open_rows


HEADER = """open Rubik.Cube.Slotnet59
set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Rubik.Cube.Slotnet59.Generated
"""


def module_source(imports, body, *, private_imports=(), expose=False):
    scope = "@[expose] public section" if expose else "public section"
    return "".join([
        "module\n\n",
        *(f"public import {dependency}\n" for dependency in imports),
        *(f"import {dependency}\n" for dependency in private_imports),
        f"\n{scope}\n\n{HEADER}\n{body}\nend Rubik.Cube.Slotnet59.Generated\n",
    ]).encode("utf-8")


def write_module(directory, name, imports, body, *, private_imports=(), expose=False, resume=False):
    source = module_source(imports, body, private_imports=private_imports, expose=expose)
    write_source(directory / f"{name}.lean", source, resume)
    print(name)


def write_source(path, source, resume):
    if resume and path.exists():
        if path.read_bytes() != source:
            raise ValueError(f"Existing source differs from the generated module: {path}")
    else:
        with path.open("xb") as output:
            output.write(source)


def write_ranked_checks(directory, name, imports, private_imports, leaves, branches,
                        resume, checks_per_module, roots):
    write = partial(write_module, directory, resume=resume)
    if not checks_per_module or len(leaves) <= checks_per_module:
        write(name, imports, "\n\n".join(leaves + branches), private_imports=private_imports)
        return

    path = directory / f"{name}.lean"
    original = None
    if resume and path.is_file():
        source = module_source(imports, "\n\n".join(leaves + branches),
                               private_imports=private_imports)
        if path.read_bytes() == source:
            if compiled_after(path, path.with_suffix(".olean"), imports + private_imports, roots):
                print(name)
                return
            original = source

    child_modules = []
    for first in range(0, len(leaves), checks_per_module):
        child = f"{name}WindowPart{first // checks_per_module}"
        write(child, imports, "\n\n".join(leaves[first:first + checks_per_module]),
              private_imports=private_imports)
        child_modules.append(child)
    if original is not None:
        backup = path.with_suffix(".unsplit.lean")
        if backup.exists() and backup.read_bytes() != original:
            raise ValueError(f"Unexpected archived proof source: {backup}")
        path.replace(backup)
    write(name, imports, "\n\n".join(branches), private_imports=child_modules)


def read_sparse(directory, stage, masks):
    """Group second masks by first-mask rank using two passes over the file."""
    counts = array("I", [0]) * len(masks)
    mask_bits = (1 << 24) - 1
    with (directory / f"{stage}.positions").open("rb") as file:
        with mmap(file.fileno(), 0, access=ACCESS_READ) as positions:
            for (position,) in iter_unpack("<Q", positions):
                first = position & mask_bits
                rank = bisect_left(masks, first)
                if rank == len(masks) or masks[rank] != first:
                    raise ValueError(f"invalid first mask: {first:#x}")
                counts[rank] += 1
            offsets = array("I", accumulate(counts, initial=0))
            cursor = offsets[:-1]
            seconds = array("I", [0]) * offsets[-1]
            for (position,) in iter_unpack("<Q", positions):
                rank = bisect_left(masks, position & mask_bits)
                seconds[cursor[rank]] = position >> 24
                cursor[rank] += 1
    return offsets, seconds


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


def emit_stage(directory, snapshots, stage, bank, width, per_part, resume=False,
               point_bridge=False, direct=False, hinted_points=False, point_permutations=None,
               fast_ranks=False, fast_unrank=False, banded=False, checks_per_module=0,
               import_roots=()):
    write = partial(write_module, directory, resume=resume)
    masks = array("I", first_masks())
    prefix = f"Slotnet59Stage{stage:02}"
    prev = f"Slotnet59Stage{stage + 1:02}"
    name = f"s{stage}"
    previous = f"s{stage + 1}Rows"
    ranker = "fastRowOrdinal" if fast_ranks else "rowOrdinal"
    after = "readRow targetRows" if stage == 38 else f"{previous}.bitmap ∘ {ranker}"
    context_imports = ["Rubik.Slotnet59RankBlocks", "Rubik.Slotnet59PackedCheckpoints",
                       "Rubik.Slotnet59AtomicPicker", bank]
    if stage < 38:
        context_imports.append(f"{prev}Data")
        if fast_ranks:
            context_imports.append("Rubik.Slotnet59RankTables")
    if fast_unrank:
        context_imports.append("Rubik.Slotnet59FastUnrank")
    use_band_windows = banded and fast_unrank and stage != 1
    if use_band_windows:
        context_imports.append("Rubik.Slotnet59BandWindows")
    context = f"{prefix}Context"
    stepped_points = point_permutations is not None
    point_rows = point_bridge or stepped_points
    if stepped_points:
        point_stage = f"Slotnet59Points{stage + 1:02}"
        write(context, ["Rubik.Slotnet59PointBitmap", f"{point_stage}Data"], f"""
def {name}Stage : Rubik.Cube.OneTurnStage := firstStages[{stage - 1}]'(by decide)
""", expose=True)
        hint = successor_hints(snapshots / f"{stage + 1}.positions",
                               point_permutations[2 * (stage - 1):2 * stage])
    elif point_bridge:
        write(context, ["Rubik.Slotnet59PointBitmap", f"Slotnet59Points{stage:02}Data"], f"""
def {name}Contains : BitVec 48 → Bool := p{stage}Points.contains
""", expose=True)
    else:
        if banded:
            picker = f"{bank}.picker"
        elif direct:
            picker = f"libraryPicker {bank}.verifiedBankLookup"
        else:
            picker = "atomicPicker (libraryPicker verifiedBankLookup)"
        write(context, context_imports, f"""
def {name}Picker : SwitchPicker := {picker}
def {name}After : BitVec 24 → Nat := {after}
def {name}Stage : Rubik.Cube.OneTurnStage := firstStages[{stage - 1}]'(by decide)
""", expose=True)
    if stage == 1:
        emit_final(write, prefix, context, prev, len(masks), width, per_part, fast_ranks, fast_unrank)
        return
    check = f"{name}Picker {name}After {name}Stage"
    check_method = "fastCheck" if fast_unrank else "check"
    branch_rule = "fastCheck_branch" if fast_unrank else "check_branch"
    sound_rule = "sound_fastCheck" if fast_unrank else "sound"
    data_modules = []
    check_modules = []
    parts = []
    stages = f"(firstStages.drop {stage - 1})"

    def sound_type(node):
        return f"BitmapSound ({node}.bitmap ∘ rowOrdinal) {stages}"

    def declare_node(data, proofs, node, cut, left, right, private=False):
        data.append(f"def {node} : RankBlocks := .branch {cut} {left} {right}")
        visibility = "private " if private else ""
        if point_rows:
            proofs.append(f"""{visibility}theorem {node}Sound : {sound_type(node)} :=
  RankBlocks.sound_fork {cut} {left} {right} _ {left}Sound {right}Sound""")
        else:
            proofs.append(f"""{visibility}theorem {node}Checked : {node}.{check_method} {check} = true :=
  RankBlocks.{branch_rule} {check} {cut} {left} {right} {left}Checked {right}Checked""")

    with ExitStack() as stack:
        if stage > 15:
            offsets, seconds = read_sparse(snapshots, stage, masks)
            starts = [i for i in range(0, len(masks), width)
                      if offsets[i] != offsets[min(i + width, len(masks))]]
            columns = {mask: index for index, mask in enumerate(
                mask for mask in range(1 << 16) if mask.bit_count() == 8
            )}

            def seeds_for(rank):
                return seconds[offsets[rank]:offsets[rank + 1]]

            def read(rank):
                bits = 0
                for second in seeds_for(rank):
                    bits |= 1 << columns[compact_mask(masks[rank], second)]
                return bits
        else:
            source = open_rows(stack, snapshots, stage, len(masks))
            read = lambda i: bitmap(source, i)
            starts = range(0, len(masks), width)
        for offset in range(0, len(starts), per_part):
            data, leaves, blocks = [], [], []
            part = f"{name}Part{offset // per_part}"
            for start in starts[offset:offset + per_part]:
                rows = [read(i) for i in range(start, min(start + width, len(masks)))]
                if not any(rows):
                    continue
                block = f"{name}Block{start}"
                values = ",\n    ".join(lean_bitmap(bits) for bits in rows)
                if point_rows:
                    data.append(f"""def {block}Rows : RankBlock := ⟨{start}, #[{values}]⟩
def {block} : RankBlocks := .leaf {block}Rows""")
                    if stepped_points:
                        seeds = ",\n    ".join(
                            "[" + ", ".join(f"({b}#24, {hint((b << 24) | masks[i])})"
                                            for b in seeds_for(i)) + "]"
                            for i in range(start, start + len(rows))
                        )
                        leaves.append(f"""private def {block}Seeds : Array (List (BitVec 24 × Nat)) := #[{seeds}]

theorem {block}Sound : {sound_type(block)} :=
  RankBlock.sound_hintedPoints {block}Rows p{stage + 1}Points {name}Stage _ {block}Seeds
    p{stage + 1}Routed (by decide +kernel)""")
                    else:
                        seeds = ",\n    ".join(
                            "[" + ", ".join(f"{b}#24" for b in seeds_for(i)) + "]"
                            for i in range(start, start + len(rows))
                        )
                        leaves.append(f"""private def {block}Seeds : Array (List (BitVec 24)) := #[{seeds}]

theorem {block}Sound : {sound_type(block)} :=
  RankBlock.sound_points {block}Rows {name}Contains {block}Seeds _ p{stage}Sound
    (by decide +kernel)""")
                else:
                    data.append(f"def {block} : RankBlocks := .leaf ⟨{start}, #[{values}]⟩")
                    band_rewrite = ""
                    if use_band_windows:
                        band_rewrite = f"""  change {block}.fastCheck
    (numericBandPicker {bank}.stage {bank}.rules) {name}After {bank}.stage = true
  rw [← RankBlocks.bandCheck_eq]
"""
                    leaves.append(f"""theorem {block}Checked : {block}.{check_method} {check} = true := by
{band_rewrite}  decide +kernel""")
                blocks.append((start, block))
            if not blocks:
                continue
            proofs = []
            root = joins(blocks, part, lambda *node: declare_node(data, proofs, *node))
            part_module = f"{prefix}DataPart{offset // per_part}"
            check_module = f"{prefix}Check{offset // per_part}"
            write(part_module, ["Rubik.Slotnet59RankBlocks"], "\n\n".join(data), expose=True)
            point_proof = "HintProof" if hinted_points else "Proof"
            if stepped_points:
                private_imports = [f"{point_stage}HintProof"]
            else:
                private_imports = [f"Slotnet59Points{stage:02}{point_proof}"] if point_bridge else []
            write_ranked_checks(directory, check_module, [part_module, context], private_imports,
                                leaves, proofs, resume, checks_per_module, import_roots)
            data_modules.append(part_module)
            check_modules.append(check_module)
            parts.append((blocks[0][0], root))
    data, proofs = [], []
    root = joins(parts, f"{name}Tree", lambda *node: declare_node(data, proofs, *node, private=True))
    data.append(f"def {name}Rows : RankBlocks := {root}")
    write(f"{prefix}Data", data_modules, "\n\n".join(data), expose=True)
    proof_imports = [*check_modules]
    sound = "targetBitmap_sound"
    if stage < 38 and not point_rows:
        proof_imports.append(f"{prev}Proof")
        sound = f"s{stage + 1}Sound"
        if fast_ranks:
            sound = f"(fastRows_sound {previous}.bitmap _ {sound})"
    if point_rows:
        proofs.append(f"""theorem {name}Sound : {sound_type(f"{name}Rows")} := {root}Sound

#print axioms {name}Sound""")
    else:
        proofs.append(f"""theorem {name}Sound : BitmapSound ({name}Rows.bitmap ∘ rowOrdinal)
    (firstStages.drop {stage - 1}) := by
  change BitmapSound ({name}Rows.bitmap ∘ rowOrdinal) ({name}Stage :: firstStages.drop {stage})
  exact RankBlocks.{sound_rule} {check} _ {name}Rows {sound} {root}Checked

#print axioms {name}Sound""")
    write(f"{prefix}Proof", [f"{prefix}Data"], "\n\n".join(proofs), private_imports=proof_imports)


def emit_final(write, prefix, context, prev, row_count, width, per_part, fast_ranks, fast_unrank):
    blocks = (row_count + width - 1) // width
    test = "s1Window"
    window = "checkFastWindow" if fast_unrank else "checkWindow"
    common_check = (f"{window} s1Picker (fun _ => fullBitmap) s1After s1Stage"
                    f" ({width} * index) {width}")
    shared = f"{prefix}Window"
    write(shared, [context], f"def {test} (index : Nat) : Prop := {common_check} = true", expose=True)

    bounds = {}

    def declare_node(proofs, node, cut, left, right, private=False):
        lo, hi = bounds[left][0], bounds[right][1]
        bounds[node] = (lo, hi)
        visibility = "private " if private else ""
        proofs.append(f"""{visibility}theorem {node} : WindowChecks {test} {lo} {hi} :=
  WindowChecks.append (test := {test}) (lo := {lo}) (mid := {cut}) (hi := {hi})
    {left} {right}""")

    check_modules, parts = [], []
    for start in range(0, blocks, per_part):
        entries, proofs = [], []
        part = f"s1Part{start}"
        for i in range(start, min(start + per_part, blocks)):
            leaf = f"s1Block{i}"
            bounds[leaf] = (i, i + 1)
            proofs.append(f"""theorem {leaf} : WindowChecks {test} {i} {i + 1} :=
  WindowChecks.single (test := {test}) (i := {i}) (by
    unfold {test}
    decide +kernel)""")
            entries.append((i, leaf))
        root = joins(entries, part, lambda *node: declare_node(proofs, *node))
        check_module = f"{prefix}Check{start}"
        write(check_module, [shared], "\n\n".join(proofs))
        check_modules.append(check_module)
        parts.append((start, root))
    proofs = []
    root = joins(parts, "s1Tree", lambda *node: declare_node(proofs, *node, private=True))
    windows_checked = f"{prefix}WindowsChecked"
    proofs.append(f"""theorem allEntryWindows : WindowChecks {test} 0 {blocks} := {root}

#print axioms allEntryWindows""")
    write(windows_checked, [shared], "\n\n".join(proofs), private_imports=check_modules)

    previous_sound = "(fastRows_sound s2Rows.bitmap _ s2Sound)" if fast_ranks else "s2Sound"
    final_check = (f"simpa only [{test}, checkFastWindow_eq] using allEntryWindows i (Nat.zero_le i) hi"
                   if fast_unrank else "exact allEntryWindows i (Nat.zero_le i) hi")
    write(f"{prefix}Proof", ["Rubik.Slotnet59First"], f"""theorem firstCover : FirstCover := by
  apply firstCover_of_fullBitmap
  change BitmapSound ((fun _ => fullBitmap) ∘ rowOrdinal) (s1Stage :: firstStages.drop 1)
  apply checkWindows_sound s1Picker (fun _ => fullBitmap) s1After s1Stage _ {width} {blocks}
    (by decide) {previous_sound}
  intro i hi
  {final_check}

#print axioms firstCover""", private_imports=[f"{prev}Proof", windows_checked])
    write("Slotnet59VerifiedBounds", ["Rubik.Slotnet59Odd"], """
open Filter

theorem evenUpper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Move m),
      ∃ word : List (Move m), Solves word (execute scramble solved) ∧
        (word.length : ℝ) ≤ (59 / 4 + ε) *
          (2 * ((m : ℝ) + 1)) ^ 2 / lg (2 * ((m : ℝ) + 1)) :=
  even_cube_upper firstCover ε hε

theorem oddUpper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ scramble : List (Odd.Move m),
      ∃ word : List (Odd.Move m),
        Odd.execute word (Odd.execute scramble Odd.solved) = Odd.solved ∧
        (word.length : ℝ) ≤ (59 / 4 + ε) *
          (2 * ((m : ℝ) + 1) + 1) ^ 2 / lg (2 * ((m : ℝ) + 1) + 1) :=
  odd_cube_upper firstCover ε hε

#print axioms evenUpper
#print axioms oddUpper
""", private_imports=[f"{prefix}Proof"])


def emit_points(directory, snapshots, stage, width, per_part, resume=False, data_only=False):
    write = partial(write_module, directory, resume=resume)
    prefix = f"Slotnet59Points{stage:02}"
    prev = f"Slotnet59Points{stage + 1:02}"
    name = f"p{stage}"
    context = f"{prefix}Context"
    imports = ["Rubik.Slotnet59PackedPoints"]
    after = "fun key => key == packGroups groupTarget"
    if stage < 38:
        imports.append(f"{prev}Data")
        after = f"p{stage + 1}Points.contains"
    write(context, imports, f"""
def {name}After : BitVec 48 → Bool := {after}
def {name}Stage : Rubik.Cube.OneTurnStage := firstStages[{stage - 1}]'(by decide)
""", expose=True)
    action = f"{name}After {name}Stage"
    data_modules, check_modules, parts = [], [], []

    def declare_node(data, proofs, node, cut, left, right, private=False):
        data.append(f"def {node} : PointTree := .fork {cut} {left} {right}")
        visibility = "private " if private else ""
        proofs.append(f"""{visibility}theorem {node}Checked : {node}.check {action} = true :=
  PointTree.check_fork {action} {cut} {left} {right} {left}Checked {right}Checked""")

    for part_idx, rows in point_parts(snapshots / f"{stage}.positions", width, per_part):
        data, proofs, buckets = [], [], []
        part = f"{name}Part{part_idx}"
        for index, bucket_keys in enumerate(rows):
            bucket = f"{part}Bucket{index}"
            payload = point_payload(bucket_keys)
            data.append(f"def {bucket} : PointTree := .bucket {len(bucket_keys)} 0x{payload:x}")
            proofs.append(f"""theorem {bucket}Checked : {bucket}.check {action} = true := by
  decide +kernel""")
            buckets.append((bucket_keys[0], bucket))
        root = joins(buckets, part, lambda *node: declare_node(data, proofs, *node))
        part_module = f"{prefix}DataPart{part_idx}"
        check_module = f"{prefix}Check{part_idx}"
        write(part_module, ["Rubik.Slotnet59PackedPoints"], "\n\n".join(data), expose=True)
        if not data_only:
            write(check_module, [part_module, context], "\n\n".join(proofs))
        data_modules.append(part_module)
        check_modules.append(check_module)
        parts.append((buckets[0][0], root))
    data, proofs = [], []
    root = joins(parts, f"{name}Tree", lambda *node: declare_node(data, proofs, *node, private=True))
    data.append(f"def {name}Points : PointTree := {root}")
    write(f"{prefix}Data", data_modules, "\n\n".join(data), expose=True)
    if data_only:
        return parts
    previous = "targetPoints_sound"
    proof_imports = [*check_modules]
    if stage < 38:
        proof_imports.append(f"{prev}Proof")
        previous = f"p{stage + 1}Sound"
    proofs.append(f"""theorem {name}Sound : PointSound {name}Points.contains
    (firstStages.drop {stage - 1}) := by
  change PointSound {name}Points.contains ({name}Stage :: firstStages.drop {stage})
  exact PointTree.sound {action} _ {name}Points {previous} {root}Checked

#print axioms {name}Sound""")
    write(f"{prefix}Proof", [f"{prefix}Data"], "\n\n".join(proofs), private_imports=proof_imports)


def point_parts(path, width, per_part):
    with path.open("rb") as file, mmap(file.fileno(), 0, access=ACCESS_READ) as positions:
        keys = (k for (k,) in iter_unpack("<Q", positions))
        count = (len(positions) // 8 + width * per_part - 1) // (width * per_part)
        for part_index in range(count):
            buckets = []
            for _ in range(per_part):
                bucket = list(islice(keys, width))
                if not bucket:
                    break
                buckets.append(bucket)
            yield part_index, buckets
        del keys


def point_payload(keys):
    return int.from_bytes(b"".join(key.to_bytes(6, "little") for key in keys), "little")


def module_imports(source):
    with source.open(encoding="utf-8") as file:
        for line in file:
            words = line.split()
            if words[:1] == ["import"] or words[:2] == ["public", "import"]:
                yield words[-1]
            elif "section" in words:
                return


def compiled_after(source, target, imports, roots):
    outputs = [target, target.with_suffix(".olean.private"), target.with_suffix(".olean.server")]
    if not all(path.is_file() and path.stat().st_size for path in outputs):
        return False
    oldest = min(path.stat().st_mtime_ns for path in outputs)
    if oldest < source.stat().st_mtime_ns:
        return False
    for name in imports:
        relative = Path(*name.split(".")).with_suffix(".olean")
        dependency = next((root / relative for root in roots if (root / relative).is_file()), None)
        if dependency is None or dependency.stat().st_mtime_ns > oldest:
            return False
    return True


def available_memory():
    if os.name == "nt":
        from ctypes import Structure, WinDLL, WinError, byref, c_uint32, c_uint64, sizeof

        class MemoryStatus(Structure):
            _fields_ = [("size", c_uint32), ("load", c_uint32),
                        ("physical", c_uint64), ("free_physical", c_uint64),
                        ("commit", c_uint64), ("free_commit", c_uint64),
                        ("virtual", c_uint64), ("free_virtual", c_uint64),
                        ("extended_virtual", c_uint64)]

        status = MemoryStatus()
        status.size = sizeof(status)
        if not WinDLL("kernel32", use_last_error=True).GlobalMemoryStatusEx(byref(status)):
            raise WinError()
        return min(status.free_physical, status.free_commit)
    with Path("/proc/meminfo").open() as info:
        for line in info:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    raise RuntimeError("could not determine available memory")


def compile_stage(output, names, lean, env, jobs, resume, free_memory_gib=0, worker_memory_gib=0):
    imports = {name: list(module_imports(output / f"{name}.lean")) for name in names}
    waiting = {name: set(imports[name]).intersection(imports) for name in names}
    roots = [Path(root) for root in env["LEAN_PATH"].split(os.pathsep)]
    ready = deque(name for name in names if not waiting[name])
    log = Lock()
    launch = Condition()
    failed = False
    running = 0
    reserve = free_memory_gib * (1 << 30)
    worker_reserve = worker_memory_gib * (1 << 30)

    def compile_module(name):
        nonlocal running
        source = output / f"{name}.lean"
        target = output / f"{name}.olean"
        if resume and compiled_after(source, target, imports[name], roots):
            with log:
                print(f"Reusing {name}", file=sys.stderr, flush=True)
            return
        # These modules use kernel reduction and do not need executable object code.
        command = [lean, f"--root={output}", "-DautoImplicit=false",
                   "-Dcompiler.postponeCompile=true", "-o", target, source]
        with launch:
            announced = False
            while not failed:
                threshold = reserve + running * worker_reserve
                if not threshold or available_memory() >= threshold:
                    break
                if not announced:
                    with log:
                        print(f"Waiting for {threshold / (1 << 30):g} GiB free memory before checking {name}",
                              file=sys.stderr, flush=True)
                    announced = True
                launch.wait(10)
            if failed:
                return
            with log:
                print(f"Checking {name}", file=sys.stderr, flush=True)
            child = subprocess.Popen(command, env=env)
            running += 1
        try:
            if child.wait():
                raise subprocess.CalledProcessError(child.returncode, command)
        finally:
            with launch:
                running -= 1
                launch.notify_all()

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        active = {}
        while ready or active:
            while ready and len(active) < jobs:
                name = ready.popleft()
                active[pool.submit(compile_module, name)] = name
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in done:
                try:
                    task.result()
                except BaseException:
                    with launch:
                        failed = True
                        launch.notify_all()
                    raise
                name = active.pop(task)
                waiting.pop(name)
                for dependent, needs in waiting.items():
                    if name in needs:
                        needs.remove(name)
                        if not needs:
                            # Successor checks can start as soon as the data root is available.
                            if dependent.endswith("Data"):
                                ready.appendleft(dependent)
                            else:
                                ready.append(dependent)
    if waiting:
        raise ValueError(f"Unresolved generated imports: {', '.join(waiting)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshots", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("bank")
    parser.add_argument("stage", type=int, choices=range(1, 39))
    parser.add_argument("--window-rows", type=int, default=32)
    parser.add_argument("--windows-per-module", type=int, default=128)
    parser.add_argument("--checks-per-module", type=int, default=0,
                        help="split ranked checks into smaller workers while preserving data modules")
    parser.add_argument("--through", type=int, help="last stage to generate, counting down")
    parser.add_argument("--lean", help="compile each generated module with this Lean executable")
    parser.add_argument("--jobs", type=int, default=1, help="simultaneous Lean processes")
    parser.add_argument("--free-memory-gib", type=int, default=0,
                        help="wait for this much available RAM and commit before a new Lean process")
    parser.add_argument("--worker-memory-gib", type=float, default=0,
                        help="increase the launch threshold for each active Lean process")
    parser.add_argument("--resume", action="store_true",
                        help="reuse matching generated files from the same verifier build")
    subset = parser.add_mutually_exclusive_group()
    subset.add_argument("--data-only", action="store_true",
                        help="compile generated data without requiring the preceding proof")
    subset.add_argument("--checks-only", action="store_true",
                        help="compile data and checks without assembling the stage theorem")
    point_mode = parser.add_mutually_exclusive_group()
    point_mode.add_argument("--points", action="store_true",
                            help="check raw positions for sparse stages 38 through 16")
    point_mode.add_argument("--points-bridge", action="store_true",
                            help="convert checked raw positions to the ranked checkpoint format")
    point_mode.add_argument("--step-from-points", type=Path, metavar="PERMUTATIONS",
                            help="check a ranked stage against the next stage's hinted points")
    point_mode.add_argument("--direct", action="store_true",
                            help="use complete stage diagrams from the bank's namespace")
    point_mode.add_argument("--banded", action="store_true",
                            help="use a verified bank indexed by free-wire counts")
    parser.add_argument("--hinted-points", action="store_true",
                        help="bridge from the point_hints.py proof")
    parser.add_argument("--fast-ranks", action="store_true",
                        help="use the checked split tables for successor row ranks")
    parser.add_argument("--fast-unrank", action="store_true",
                        help="use the checked binomial table for the window's input masks")
    args = parser.parse_args()
    if args.window_rows <= 0 or args.windows_per_module <= 0:
        parser.error("window and module sizes must be positive")
    if args.checks_per_module < 0:
        parser.error("--checks-per-module must be nonnegative")
    if args.jobs <= 0:
        parser.error("--jobs must be positive")
    if args.free_memory_gib < 0 or not 0 <= args.worker_memory_gib < float("inf"):
        parser.error("memory reserves must be finite and nonnegative")
    if args.hinted_points and not args.points_bridge:
        parser.error("--hinted-points requires --points-bridge")
    if (args.fast_ranks or args.fast_unrank) and (args.points or args.points_bridge or args.step_from_points):
        parser.error("the fast window options apply to ranked checkpoint transitions")
    last = args.stage if args.through is None else args.through
    if not 1 <= last <= args.stage:
        parser.error("--through must be between 1 and the starting stage")
    if (args.points or args.points_bridge) and last < 16:
        parser.error("raw position checkpoints end at stage 16")
    if args.step_from_points and (not 16 <= args.stage < 38 or last != args.stage):
        parser.error("--step-from-points checks a single stage from 16 through 37")
    point_permutations = read_permutations(args.step_from_points) if args.step_from_points else None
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
            if args.points:
                emit_points(output, args.snapshots, stage, args.window_rows,
                            args.windows_per_module, resume=args.resume)
            else:
                emit_stage(output, args.snapshots, stage, args.bank, args.window_rows,
                           args.windows_per_module, resume=args.resume,
                           point_bridge=args.points_bridge, direct=args.direct,
                           hinted_points=args.hinted_points, point_permutations=point_permutations,
                           fast_ranks=args.fast_ranks, fast_unrank=args.fast_unrank,
                           banded=args.banded, checks_per_module=args.checks_per_module,
                           import_roots=tuple(map(Path, roots)))
        names = modules.getvalue()
        print(names, end="", flush=True)
        if args.lean:
            selected = names.splitlines()
            if args.data_only:
                selected = [name for name in selected if name.endswith("Data") or "DataPart" in name]
            if args.checks_only:
                selected = [name for name in selected if not name.endswith("Proof") and
                            name != "Slotnet59VerifiedBounds"]
            compile_stage(output, selected, args.lean, env, args.jobs, args.resume,
                          args.free_memory_gib, args.worker_memory_gib)


if __name__ == "__main__":
    main()
