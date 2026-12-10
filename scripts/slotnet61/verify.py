"""Build the unconditional 13.63744 theorems using freshly generated witnesses."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

from emit_counts import emit_assembly, rare_stages
from emit_finishers import emit_finishers
from emit_grouped import emit_grouped
from emit_grouped_second import emit_grouped_second


def verify(jobs):
    work = Path(".lake/slotnet61-certificate")
    source = work / "src"
    output = Path(".lake/build/lib/lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(
        ["lake", "build", "+Rubik.Slotnet61LookaheadGroupedCheck:olean",
         "+Rubik.Slotnet61LookaheadGroupedTailCheck:olean",
         "+Rubik.Slotnet61LookaheadFinisherCircuit:olean",
         "+Rubik.Slotnet61LookaheadCensus:olean",
         "+Rubik.Slotnet61LookaheadPaletteReflection:olean",
         "+Rubik.Slotnet61LookaheadSharedPacket:olean",
         "+Rubik.Slotnet61LookaheadEvenSolver:olean", "+Rubik.Slotnet61LookaheadOddSolver:olean"],
        env=env, check=True,
    )
    subprocess.run(
        [sys.executable, str(Path(__file__).with_name("generate.py")), str(work),
         "--grouped-first", "--grouped-second"],
        check=True,
    )
    stages = rare_stages()
    finishers = emit_finishers(source)
    first_slots, first_bank, first_packets, first_values = emit_grouped(work, source, stages)
    second_slots, second_bank, second_packets, second_values = emit_grouped_second(work, source, stages)
    emit_assembly(source, stages, {24: first_values, 16: second_values},
                  grouped_first=True, grouped_second=True)

    def check(module, memory=8000):
        dst = output / module.with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        log = work / "verify-log" / module.with_suffix(".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open("w", encoding="utf-8") as out:
            result = subprocess.run(
                ["lake", "env", "lean", "-DautoImplicit=false", f"-M{memory}",
                 f"--root={source.resolve()}", "-o", str(dst.resolve()), str((source / module).resolve())],
                env=env, stdout=out, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise RuntimeError(f"Lean rejected {module}. See {log}")
        print("Checked", module.as_posix(), flush=True)

    def check_splitter(slot):
        check(slot, memory=10500)

    check(finishers)
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        check_splitter(first_slots[0])
        check(second_slots[0])
        list(workers.map(check_splitter, first_slots[1:]))
        list(workers.map(check, second_slots[1:]))
        check(first_bank)
        check(second_bank)
        list(workers.map(check, first_packets[:35] + second_packets[:35]))
        list(workers.map(check, first_packets[35:] + second_packets[35:]))
    check(Path("Rubik/Slotnet61GroupedCertificate24/All.lean"))
    check(Path("Rubik/Slotnet61GroupedCertificate16/All.lean"))
    check(Path("Rubik/Slotnet61LookaheadCertified.lean"))

    audit = source / "Audit.lean"
    audit.write_text(
        "import Rubik.Slotnet61LookaheadCertified\n"
        "open Rubik.Cube.Slotnet61.Lookahead.Certified\n"
        "#print axioms even_cube_upper\n"
        "#print axioms odd_cube_upper\n"
        "#print axioms even_ram_quadratic\n"
        "#print axioms odd_ram_quadratic\n",
        encoding="utf-8", newline="\n",
    )
    result = subprocess.run(["lake", "env", "lean", str(audit)], capture_output=True, text=True, check=True)
    print(result.stdout, end="")
    expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    if result.stdout.count(expected) != 4:
        raise RuntimeError("Unexpected axiom audit output")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    verify(args.jobs)
