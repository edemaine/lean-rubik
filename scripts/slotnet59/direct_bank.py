"""Build a namespaced Lean bank of complete stage diagrams.

Read sixteen-wire permutations on stdin, for example from windows.py
--wire-keys. The switches.cpp executable constructs each diagram. Lean
checks each part independently before the lookup module imports it.
"""

import argparse
import os
from pathlib import Path
import subprocess
import sys

from certify import compile_stage


def numeric_key(wires):
    key = 0
    for wire in wires:
        key = 16 * key + wire
    return key


def lookup(parts, indent):
    pad = " " * indent
    if len(parts) == 1:
        return f"{pad}{parts[0][1]}.lookupWireKey key"
    mid = len(parts) // 2
    return (f"{pad}if key < {parts[mid][0]} then\n{lookup(parts[:mid], indent + 2)}\n"
            f"{pad}else\n{lookup(parts[mid:], indent + 2)}")


def generate(output, bank, switches, keys, size):
    parts = []
    for start in range(0, len(keys), size):
        name = f"{bank}Part{start // size:03}"
        group = "\n".join(" ".join(map(str, key)) for key in keys[start:start + size])
        result = subprocess.run([switches, "--wire-keys"], input=group.encode("ascii") + b"\n",
                                stdout=subprocess.PIPE, check=True)
        header = b"@[expose] public section\n\n"
        before, separator, after = result.stdout.replace(b"\r\n", b"\n").partition(header)
        if not separator:
            raise ValueError("switch generator did not emit a Lean module")
        with (output / f"{name}.lean").open("xb") as file:
            file.write(before + header + f"namespace {name}\n\n".encode("ascii"))
            file.write(after + f"\nend {name}\n".encode("ascii"))
        parts.append((numeric_key(keys[start]), name))
    imports = "\n".join(f"public import {name}" for _, name in parts)
    with (output / f"{bank}.lean").open("x", encoding="utf-8", newline="\n") as file:
        file.write(f"""module

{imports}

@[expose] public section

namespace {bank}

def verifiedBankLookup (wires : List (Fin 16)) : Option Rubik.Cube.Slotnet59.VerifiedShuffle :=
  let key := wires.foldl (fun key wire => 16 * key + wire.val) 0
{lookup(parts, 2)}

end {bank}
""")
    return [*(name for _, name in parts), bank]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("bank")
    parser.add_argument("switches")
    parser.add_argument("--keys-per-module", type=int, default=304)
    parser.add_argument("--lean")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if not args.bank.isascii() or not args.bank.isidentifier():
        parser.error("bank must be a Lean identifier")
    if args.keys_per_module <= 0 or args.jobs <= 0:
        parser.error("module size and job count must be positive")
    keys = sorted({tuple(map(int, line.split())) for line in sys.stdin.buffer if line.strip()})
    if not keys or any(sorted(key) != list(range(16)) for key in keys):
        parser.error("expected at least one permutation of sixteen wires")
    args.output.mkdir(parents=True, exist_ok=True)
    output = args.output.resolve()
    names = generate(output, args.bank, args.switches, keys, args.keys_per_module)
    print("\n".join(names), flush=True)
    if args.lean:
        env = os.environ.copy()
        roots = [str(output)]
        if "LEAN_PATH" in env:
            roots.append(env["LEAN_PATH"])
        env["LEAN_PATH"] = os.pathsep.join(roots)
        env.setdefault("LEAN_NUM_THREADS", "1")
        compile_stage(output, names, args.lean, env, args.jobs, resume=False)


if __name__ == "__main__":
    main()
