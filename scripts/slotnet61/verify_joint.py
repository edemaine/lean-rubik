"""Generate the 13.49024 certificates and check them with the Lean kernel."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys

from emit_joint import MODULE, NAMESPACE, PrefixInputs, emit_certified, emit_prefix_join, emit_tail
from generate_joint import ROOTS, frequencies


def verify(work, packets, regenerate, jobs, window_rows, block_rows, memory_mib, segment):
    work.mkdir(parents=True, exist_ok=True)
    source = work / "src"
    output = Path(".lake/build/lib/lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(["lake", "--fail-fast", "build", "+Rubik.Slotnet61LookaheadPrefixWindows:olean",
                    "+Rubik.Slotnet61LookaheadBound:olean"], env=env, check=True)
    if regenerate:
        subprocess.run([sys.executable, str(Path(__file__).with_name("generate.py")),
                        str(packets), "--phase", "16"], check=True)
        frequencies(work, packets)

    subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20", "-fopenmp",
                    str(Path(__file__).with_name("count_joint.cpp")),
                    "-o", str(work / "count_windows.exe")], check=True)
    prefix = PrefixInputs(work, block_rows)

    def check(module):
        dst = output / module.with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        log = work / "logs" / module.with_suffix(".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open("w", encoding="utf-8") as stream:
            command = [
                "lake", "env", "lean", "-DautoImplicit=false", f"-M{memory_mib}",
                f"--root={source.resolve()}", "-o", str(dst.resolve()), str((source / module).resolve())
            ]
            result = subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(f"Lean rejected {module}. See {log}")
        print("Checked", module.as_posix(), flush=True)

    def check_window(window):
        start, end, _ = window
        check(prefix.emit_window(source, start, end))

    lo, hi = segment if segment is not None else (0, ROOTS)
    windows = [(i, min(i + window_rows, hi), f"Window{i:06}") for i in range(lo, hi, window_rows)]
    check(prefix.emit_base(source))
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        if segment is None:
            tail = iter(emit_tail(work, packets, source))
            check(next(tail))  # Mass and bit planes are shared by the suffix packets.
            *tail_checks, tail_assembly = tail
            for i in range(0, len(tail_checks), jobs):
                list(workers.map(check, tail_checks[i:i + jobs]))
            check(tail_assembly)
        for i in range(0, len(windows), jobs):
            list(workers.map(check_window, windows[i:i + jobs]))
    if segment is not None:
        return

    for module in emit_prefix_join(work, source, windows):
        check(module)
    check(emit_certified(source))
    audit = source / "AuditJoint.lean"
    audit.write_text(
        f"""import Rubik.Slotnet61LookaheadJointCertified
open {NAMESPACE}
#print axioms even_cube_upper
#print axioms odd_cube_upper
""", encoding="utf-8", newline="\n")
    result = subprocess.run(["lake", "env", "lean", str(audit)], capture_output=True, text=True, check=True)
    print(result.stdout, end="")
    expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    if result.stdout.count(expected) != 2:
        raise RuntimeError("Unexpected axiom audit output")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, default=Path(".lake/slotnet61-joint"))
    parser.add_argument("--packets", type=Path, help="directory for the second routing packets")
    parser.add_argument("--reuse-inputs", action="store_true", help="use the already generated inputs")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--window-rows", type=int, default=128)
    parser.add_argument("--kernel-block-rows", type=int, default=2)
    parser.add_argument("--memory-mib", type=int, default=8000)
    parser.add_argument("--segment", metavar=("START", "END"), nargs=2, type=int,
                        help="check only the prefix roots in this half-open interval")
    args = parser.parse_args()
    if args.jobs < 1 or args.window_rows < 1:
        parser.error("--jobs and --window-rows must be positive")
    if not 1 <= args.kernel_block_rows <= 117 or args.memory_mib < 1:
        parser.error("--kernel-block-rows must be in [1, 117] and --memory-mib must be positive")
    if args.segment is not None and not 0 <= args.segment[0] < args.segment[1] <= ROOTS:
        parser.error(f"--segment must be a nonempty subinterval of [0, {ROOTS})")
    args.packets = args.packets if args.packets is not None else args.work / "packets"
    verify(args.work, args.packets, not args.reuse_inputs, args.jobs, args.window_rows,
           args.kernel_block_rows, args.memory_mib, args.segment)


if __name__ == "__main__":
    main()
