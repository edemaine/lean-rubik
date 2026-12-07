"""Build the unconditional 13.63744 theorems using freshly generated witnesses."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

from emit import emit
from emit_counts import emit_assembly, emit_count, rare_stages


def verify(jobs):
    work = Path(".lake/slotnet61-certificate")
    source = work / "src"
    output = Path(".lake/build/lib/lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(
        ["lake", "build", "+Rubik.Slotnet61LookaheadTable:olean", "+Rubik.Slotnet61LookaheadReplay:olean",
         "+Rubik.Slotnet61LookaheadEvenSolver:olean", "+Rubik.Slotnet61LookaheadOddSolver:olean"],
        env=env, check=True,
    )
    subprocess.run([sys.executable, str(Path(__file__).with_name("generate.py")), str(work)], check=True)
    packets = emit(work, source)
    stages = rare_stages()
    values = {24: [], 16: []}
    counts = []
    for phase, size, length, offset in [(24, 735471, 31, 0), (16, 900900, 30, 31)]:
        for index in range(70):
            path, row = emit_count(work, source, phase, index, size, length, offset, stages)
            counts.append(Path(path))
            values[phase].append(row)
    emit_assembly(source, stages, values)

    def check(module):
        dst = output / module.with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        log = work / "verify-log" / module.with_suffix(".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open("w", encoding="utf-8") as out:
            result = subprocess.run(
                ["lake", "env", "lean", "-DautoImplicit=false", "-M8000",
                 f"--root={source.resolve()}", "-o", str(dst.resolve()), str((source / module).resolve())],
                env=env, stdout=out, stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise RuntimeError(f"Lean rejected {module}. See {log}")
        print("Checked", module.as_posix(), flush=True)

    def check_packet_and_count(pair):
        packet, count = pair
        check(packet)
        check(count)

    with ThreadPoolExecutor(max_workers=jobs) as workers:
        list(workers.map(check_packet_and_count, zip(packets, counts, strict=True)))
    check(Path("Rubik/Slotnet61Certificate24/All.lean"))
    check(Path("Rubik/Slotnet61Certificate16/All.lean"))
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
