"""Replay slotnet59 into an external Lean import directory.

Build Rubik.Slotnet59PointBitmap and Rubik.Slotnet59BandWindows with Lake first.
Run this script under `lake env` with the checkpoint directory from coverage.cpp,
the wire permutations from EmitPermutations.lean, and the switches.cpp
executable. The complete run emits Slotnet59VerifiedBounds.olean and audits
both bounds.

Use --checks-per-module to lower the memory required by each ranked check.
Resume with the same value to reuse the generated proof modules.
"""

import argparse
from array import array
import os
from pathlib import Path
import subprocess
import sys

from band_bank import generate as generate_band_bank
from certify import compile_stage, module_imports, write_source
from direct_bank import generate as generate_wire_bank
from point_index import BUCKET_WIDTH, read_permutations
from windows import first_masks, relative_key


AXIOM_AUDIT = """import Slotnet59Stage01Proof
import Slotnet59VerifiedBounds
import Lean.Util.CollectAxioms

open Lean Elab Command Rubik.Cube.Slotnet59.Generated

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for declaration in #[``firstCover, ``evenUpper, ``oddUpper] do
    let axioms ← collectAxioms declaration
    let unexpected := axioms.filter fun name => !(allowed.contains name)
    unless unexpected.isEmpty do
      throwError "{declaration} depends on extra axioms {unexpected}"
    logInfo m!"{declaration} uses axioms {axioms}"
"""


def run(script, *arguments):
    subprocess.run([sys.executable, "-Bu", "-X", "utf8", Path(__file__).with_name(script),
                    *map(str, arguments)], check=True)


def lean_environment(output):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output), *filter(None, [env.get("LEAN_PATH")])])
    env.setdefault("LEAN_NUM_THREADS", "1")
    return env


def check_bank(output, name, generate, lean, jobs, reserve, per_worker):
    source = output / f"{name}.lean"
    if source.is_file():
        modules = [*module_imports(source), name]
    else:
        modules = generate()
    compile_stage(output, modules, lean, lean_environment(output), jobs, resume=True,
                  free_memory_gib=reserve, worker_memory_gib=per_worker)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshots", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("permutations", type=Path)
    parser.add_argument("switches")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--free-memory-gib", type=int, default=0)
    parser.add_argument("--worker-memory-gib", type=float, default=0)
    parser.add_argument("--from-stage", type=int, default=38)
    parser.add_argument("--through", type=int, default=1)
    parser.add_argument("--reuse-point-parts", type=int, default=0)
    parser.add_argument("--checks-per-module", type=int, default=0,
                        help="maximum leaf checks per ranked proof module, or zero for the default")
    args = parser.parse_args()
    if not 1 <= args.through <= args.from_stage <= 38:
        parser.error("replay stages must be in descending order between 38 and 1")
    if (args.jobs < 1 or args.reuse_point_parts < 0 or args.free_memory_gib < 0
            or args.checks_per_module < 0):
        parser.error("invalid worker count, reused shard count, or free memory requirement")
    if not 0 <= args.worker_memory_gib < float("inf"):
        parser.error("worker memory reserve must be finite and nonnegative")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    args.snapshots = args.snapshots.resolve()
    args.permutations = args.permutations.resolve()
    options = ("--lean", args.lean, "--jobs", args.jobs,
               "--free-memory-gib", args.free_memory_gib,
               "--worker-memory-gib", args.worker_memory_gib)
    ranked_options = (*options, "--checks-per-module", args.checks_per_module)
    atomic_bank = "Slotnet59ModuleBank"
    if args.from_stage >= 18:
        run("certify.py", args.snapshots, output, atomic_bank, args.from_stage,
            "--points", "--through", max(18, args.through),
            "--window-rows", BUCKET_WIDTH, "--resume", *options)
    if args.through <= 17 <= args.from_stage:
        run("point_hints.py", args.snapshots, output, args.permutations, 17,
            "--reuse-parts", args.reuse_point_parts, *options)
    if args.through <= 16 <= args.from_stage:
        run("certify.py", args.snapshots, output, atomic_bank, 16,
            "--step-from-points", args.permutations, "--resume", *ranked_options)
    if args.through <= 15:
        permutations = read_permutations(args.permutations)
        masks = array("I", first_masks())
        for stage in range(min(15, args.from_stage), args.through - 1, -1):
            context = output / f"Slotnet59Stage{stage:02}Context.lean"
            imports = set(module_imports(context)) if context.is_file() else set()
            flags = []
            if not context.is_file() or "Rubik.Slotnet59RankTables" in imports:
                flags.append("--fast-ranks")
            if not context.is_file() or "Rubik.Slotnet59FastUnrank" in imports:
                flags.append("--fast-unrank")
            if atomic_bank in imports:
                bank = atomic_bank
            else:
                wire_bank = f"Slotnet59DenseDirect{stage:02}"
                band_bank = f"Slotnet59BandStage{stage:02}"
                wires = permutations[2 * (stage - 1):2 * stage]
                def wire_modules():
                    keys = sorted({relative_key(mask, p) for mask in masks for p in wires})
                    return generate_wire_bank(output, wire_bank, args.switches, keys, 304, resume=True)
                limits = (args.lean, args.jobs, args.free_memory_gib, args.worker_memory_gib)
                check_bank(output, wire_bank, wire_modules, *limits)
                if not context.is_file() or band_bank in imports:
                    check_bank(output, band_bank, lambda: generate_band_bank(
                        output, stage, band_bank, wire_bank, masks, wires), *limits)
                    bank = band_bank
                    flags.append("--banded")
                else:
                    bank = wire_bank
                    flags.append("--direct")
            run("certify.py", args.snapshots, output, bank, stage, *flags, "--resume", *ranked_options)
    if args.through == 1:
        if not (output / "Slotnet59VerifiedBounds.olean.private").is_file():
            raise RuntimeError("missing compiled final bound module")
        audit = output / "Slotnet59AxiomAudit.lean"
        write_source(audit, AXIOM_AUDIT.encode("utf-8"), resume=True)
        subprocess.run([args.lean, f"--root={output}", audit], env=lean_environment(output), check=True)
        print("The slotnet59 coverage proof and both bounds are kernel checked.", flush=True)


if __name__ == "__main__":
    main()
