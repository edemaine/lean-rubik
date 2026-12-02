"""Generate the 13.49024 certificates and check them with the Lean kernel."""

import argparse
import hashlib
from concurrent.futures import FIRST_EXCEPTION, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import sys
from threading import Event, Lock, Semaphore

from emit_joint import MODULE, NAMESPACE, PrefixInputs, emit_certified, emit_prefix_join, emit_tail
from generate_joint import ROOTS, frequencies


def digest_files(paths):
    digest = hashlib.sha256()
    for path in paths:
        digest.update(os.fsencode(path))
        digest.update(bytes([0]))
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
        digest.update(bytes([0]))
    return digest.hexdigest()


def checkpoint_directory(work, packets, include_suffix):
    sources = subprocess.check_output([
        "git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--",
        "Rubik", "scripts/slotnet61", "lean-toolchain", "lakefile.toml", "lake-manifest.json"
    ]).split(bytes([0]))
    paths = {Path(os.fsdecode(name)) for name in sources if name}
    paths.update(work / name for name in ["scoring.txt", "first-routes.bin"])
    if include_suffix:
        paths.add(work / "full-count.txt")
        paths.update(packets / f"16-{i:02}.bin" for i in range(70))
    return work / "checkpoints" / digest_files(sorted(paths))


def module_checkpoint(source, output):
    text = source.read_text(encoding="utf-8")
    packets = [Path(path) for path in re.findall(r'choice_packet% "([^"]+)"', text)]
    private = output.with_suffix(".olean.private")
    return digest_files([source, *packets, output, *([private] if private.exists() else [])])


def verify(work, packets, regenerate, jobs, suffix_jobs, window_rows, block_rows, memory_mib,
           segment, resume):
    work.mkdir(parents=True, exist_ok=True)
    source = work / "src"
    output = Path(".lake/build/lib/lean")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    subprocess.run(["lake", "--fail-fast", "build", "+Rubik.Slotnet61LookaheadPackedRecipe:olean",
                    "+Rubik.Slotnet61LookaheadBound:olean"], env=env, check=True)
    if regenerate:
        subprocess.run([sys.executable, str(Path(__file__).with_name("generate.py")),
                        str(packets), "--phase", "16"], check=True)
        frequencies(work, packets)

    subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20", "-fopenmp",
                    str(Path(__file__).with_name("count_joint.cpp")),
                    "-o", str(work / "count_windows.exe")], check=True)
    prefix = PrefixInputs(work, block_rows)
    checkpoints = checkpoint_directory(work, packets, segment is None)
    total_workers = max(jobs, suffix_jobs)
    worker_slots = Semaphore(total_workers)
    memory_retry = Lock()

    def check(module):
        dst = output / module.with_suffix(".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        src = source / module
        stamp = checkpoints / module.with_suffix(".sha256")
        if resume and dst.is_file() and stamp.is_file():
            if stamp.read_text(encoding="ascii") == module_checkpoint(src, dst):
                print("Reused", module.as_posix(), flush=True)
                return
        log = work / "logs" / module.with_suffix(".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        command = [
            "lake", "env", "lean", "-DautoImplicit=false", f"-M{memory_mib}",
            f"--root={source.resolve()}", "-o", str(dst.resolve()), str(src.resolve())
        ]

        def invoke():
            with log.open("w", encoding="utf-8") as stream:
                return subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT)

        with worker_slots:
            result = invoke()
        if result.returncode and re.search(r"Cannot allocate memory|std::bad_alloc",
                                          log.read_text(encoding="utf-8", errors="replace")):
            print("Retrying after host memory allocation failed for", module.as_posix(), flush=True)
            with memory_retry:
                for _ in range(total_workers):
                    worker_slots.acquire()
                try:
                    result = invoke()
                finally:
                    for _ in range(total_workers):
                        worker_slots.release()
        if result.returncode:
            raise RuntimeError(f"Lean rejected {module}. See {log}")
        stamp.parent.mkdir(parents=True, exist_ok=True)
        stamp.write_text(module_checkpoint(src, dst), encoding="ascii")
        print("Checked", module.as_posix(), flush=True)

    def check_window(window):
        start, end, _ = window
        check(prefix.emit_window(source, start, end))

    lo, hi = segment if segment is not None else (0, ROOTS)
    windows = [(i, min(i + window_rows, hi), f"Window{i:06}") for i in range(lo, hi, window_rows)]
    check(prefix.emit_base(source))
    stop = Event()

    def check_batches(items, worker, concurrency):
        with ThreadPoolExecutor(max_workers=concurrency) as workers:
            for i in range(0, len(items), concurrency):
                if stop.is_set():
                    return
                list(workers.map(worker, items[i:i + concurrency]))

    def check_suffix():
        tail = iter(emit_tail(work, packets, source))
        check(next(tail))  # Mass and bit planes are shared by the suffix packets.
        *tail_checks, tail_assembly = tail
        check_batches(tail_checks, check, suffix_jobs)
        if not stop.is_set():
            check(tail_assembly)

    if segment is not None:
        check_batches(windows, check_window, jobs)
        return

    with ThreadPoolExecutor(max_workers=2) as queue:
        tasks = [queue.submit(check_batches, windows, check_window, jobs),
                 queue.submit(check_suffix)]
        completed, _ = wait(tasks, return_when=FIRST_EXCEPTION)
        try:
            for task in completed:
                task.result()
        finally:
            stop.set()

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
    parser.add_argument("--resume", action="store_true", help="reuse matching kernel-checked outputs")
    parser.add_argument("--reuse-inputs", action="store_true", help="use the already generated inputs")
    parser.add_argument("--jobs", type=int, default=2, help="parallel prefix checks and overall worker limit")
    parser.add_argument("--suffix-jobs", type=int, default=1, help="parallel suffix checks")
    parser.add_argument("--window-rows", type=int, default=128)
    parser.add_argument("--kernel-block-rows", type=int, default=2)
    parser.add_argument("--memory-mib", type=int, default=8000)
    parser.add_argument("--segment", metavar=("START", "END"), nargs=2, type=int,
                        help="check only the prefix roots in this half-open interval")
    args = parser.parse_args()
    if min(args.jobs, args.suffix_jobs, args.window_rows) < 1:
        parser.error("--jobs, --suffix-jobs and --window-rows must be positive")
    if not 1 <= args.kernel_block_rows <= 117 or args.memory_mib < 1:
        parser.error("--kernel-block-rows must be in [1, 117] and --memory-mib must be positive")
    if args.segment is not None and not 0 <= args.segment[0] < args.segment[1] <= ROOTS:
        parser.error(f"--segment must be a nonempty subinterval of [0, {ROOTS})")
    args.packets = args.packets if args.packets is not None else args.work / "packets"
    verify(args.work, args.packets, not args.reuse_inputs, args.jobs, args.suffix_jobs, args.window_rows,
           args.kernel_block_rows, args.memory_mib, args.segment, args.resume)


if __name__ == "__main__":
    main()
