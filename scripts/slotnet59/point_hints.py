"""Compile sparse checkpoints using a supplied option and bucket index per key.

Use after the ordinary point checker has verified the preceding checkpoint.
Pass its exact windows-per-module setting to keep its bucket layout. Existing
checked shards at the starting stage can also be used.
"""

import argparse
from array import array
from bisect import bisect_left
from contextlib import redirect_stdout
from functools import partial
from io import StringIO
import os
from pathlib import Path

from certify import compile_stage, emit_points, joins, point_parts, point_payload
from certify import write_module


WIDTH = 128


def permutation_tables(permutation):
    return tuple(tuple(
        sum(((byte >> bit) & 1) << permutation[start + bit] for bit in range(8))
        for byte in range(256)
    ) for start in range(0, 24, 8))


def permute(key, tables):
    x, y, z = tables
    return (x[key & 255] | y[(key >> 8) & 255] | z[(key >> 16) & 255] |
            (x[(key >> 24) & 255] | y[(key >> 32) & 255] | z[key >> 40]) << 24)


def bucket_hints(keys, tables, successor):
    hints = bytearray()
    for key in keys:
        for choice, option in enumerate(tables):
            after = permute(key, option)
            rank = bisect_left(successor, after)
            if rank < len(successor) and successor[rank] == after:
                hints.append((rank % WIDTH) * 2 + choice)
                break
        else:
            raise ValueError(f"neither option reaches the successor checkpoint for {key:#x}")
    return int.from_bytes(hints, "little")


def emit_checked_adapter(write, output, snapshots, stage, per_part):
    """Export leaf-wise routing from already verified ordinary point checks."""
    prefix = f"Slotnet59Points{stage:02}"
    name = f"p{stage}"
    proofs, parts, imports = [], [], []
    for index, buckets in point_parts(snapshots / f"{stage}.positions", WIDTH, per_part):
        part = f"{name}Part{index}"
        root = f"{part}Bucket0" if len(buckets) == 1 else part
        parts.append((buckets[0][0], root))
        imports.append(f"{prefix}Check{index}")

    def declare(node, cut, left, right):
        proofs.append(f"""private theorem {node}Checked : {node}.check {name}After {name}Stage = true :=
  PointTree.check_fork {name}After {name}Stage {cut} {left} {right} {left}Checked {right}Checked""")

    root = joins(parts, f"{name}Tree", declare)
    earlier = f"Slotnet59Points{stage + 1:02}Proof"
    previous = "targetPoints_sound" if stage == 38 else f"p{stage + 1}Sound"
    if stage < 38:
        imports.append(earlier)
    for module in (f"{prefix}Proof", *imports):
        if not (output / f"{module}.olean.private").is_file():
            raise ValueError(f"missing compiled predecessor: {module}")
    proofs.append(f"""theorem {name}Routed : {name}Points.Routed (firstStages.drop {stage - 1}) :=
  PointTree.routed_of_check {name}After {name}Stage _ {name}Points {previous} {root}Checked

#print axioms {name}Routed""")
    module = f"{prefix}Routed"
    write(module, [f"{prefix}Data", "Rubik.Slotnet59PointHints"], "\n\n".join(proofs),
          private_imports=[f"{prefix}Context", *imports])
    return module


def emit_hinted(write, output, snapshots, stage, per_part, permutations, predecessor, reuse):
    prefix = f"Slotnet59Points{stage:02}"
    name = f"p{stage}"
    context = f"{prefix}Context"
    previous = f"p{stage + 1}"
    stages = f"(firstStages.drop {stage - 1})"
    path = snapshots / f"{stage + 1}.positions"
    successor = array("Q")
    with path.open("rb") as file:
        successor.fromfile(file, path.stat().st_size // successor.itemsize)
    tables = tuple(map(permutation_tables, permutations))
    parts = emit_points(output, snapshots, stage, WIDTH, per_part, resume=True, data_only=True)

    def declare(proofs, node, cut, left, right, private=False):
        visibility = "private " if private else ""
        proofs.append(f"""{visibility}theorem {node}Routed : {node}.Routed {stages} :=
  PointTree.routed_fork _ {cut} {left} {right} {left}Routed {right}Routed""")

    check_modules = []
    for index, rows in point_parts(snapshots / f"{stage}.positions", WIDTH, per_part):
        part = f"{name}Part{index}"
        data_module = f"{prefix}DataPart{index}"
        check_module = f"{prefix}Hint{index}"
        legacy = f"{prefix}Check{index}"
        if index < reuse:
            if not (output / f"{legacy}.olean.private").is_file():
                raise ValueError(f"missing compiled reusable shard: {legacy}")
            root = f"{part}Bucket0" if len(rows) == 1 else part
            body = f"""theorem {root}Routed : {root}.Routed {stages} :=
  PointTree.routed_of_check {name}After {name}Stage _ {root} {previous}Sound {root}Checked"""
            write(check_module, [data_module, context, "Rubik.Slotnet59PointHints"], body,
                  private_imports=[legacy, f"Slotnet59Points{stage + 1:02}Proof"])
        else:
            proofs, buckets = [], []
            for offset, keys in enumerate(rows):
                bucket = f"{part}Bucket{offset}"
                payload, hints = point_payload(keys), bucket_hints(keys, tables, successor)
                proofs.append(f"""theorem {bucket}Routed : {bucket}.Routed {stages} :=
  pointBucket_routed {previous}Points {name}Stage _ {len(keys)} 0x{payload:x}
    0x{hints:x} {previous}Routed (by decide +kernel)""")
                buckets.append((keys[0], bucket))
            joins(buckets, part, partial(declare, proofs))
            write(check_module, [data_module, context, "Rubik.Slotnet59PointHints"],
                  "\n\n".join(proofs), private_imports=[predecessor])
        check_modules.append(check_module)
    proofs = []
    root = joins(parts, f"{name}Tree", partial(declare, proofs, private=True))
    proofs.append(f"""theorem {name}Routed : {name}Points.Routed {stages} := {root}Routed

theorem {name}Sound : PointSound {name}Points.contains {stages} :=
  PointTree.routed_contains _ _ {name}Routed

#print axioms {name}Sound""")
    module = f"{prefix}HintProof"
    write(module, [f"{prefix}Data", "Rubik.Slotnet59PointHints"], "\n\n".join(proofs),
          private_imports=check_modules)
    return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshots", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("permutations", type=Path)
    parser.add_argument("stage", type=int, choices=range(16, 38))
    parser.add_argument("--through", type=int)
    parser.add_argument("--windows-per-module", type=int, default=128)
    parser.add_argument("--reuse-parts", type=int, default=0)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--free-memory-gib", type=int, default=0)
    args = parser.parse_args()
    final_stage = args.through if args.through is not None else args.stage
    if not 16 <= final_stage <= args.stage:
        parser.error("the last stage must be between 16 and the starting stage")
    if args.windows_per_module < 1 or args.reuse_parts < 0 or args.jobs < 1 or args.free_memory_gib < 0:
        parser.error("invalid shard or worker count")
    wires = tuple(map(int, args.permutations.read_text().split()))
    perms = tuple(wires[i:i + 24] for i in range(0, len(wires), 24))
    if len(perms) != 76 or any(sorted(p) != list(range(24)) for p in perms):
        parser.error("expected 76 permutations of the 24 source wires")
    output = args.output.resolve()
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output), *filter(None, [env.get("LEAN_PATH")])])
    env.setdefault("LEAN_NUM_THREADS", "1")
    write = partial(write_module, output, resume=True)
    for stage in range(args.stage, final_stage - 1, -1):
        modules = StringIO()
        with redirect_stdout(modules):
            if stage == args.stage:
                predecessor = emit_checked_adapter(write, output, args.snapshots,
                                                   stage + 1, args.windows_per_module)
            predecessor = emit_hinted(write, output, args.snapshots, stage, args.windows_per_module,
                                      perms[2 * (stage - 1):2 * stage], predecessor,
                                      args.reuse_parts if stage == args.stage else 0)
        names = modules.getvalue()
        print(names, end="", flush=True)
        compile_stage(output, names.splitlines(), args.lean, env, args.jobs, resume=True,
                      free_memory_gib=args.free_memory_gib)


if __name__ == "__main__":
    main()
