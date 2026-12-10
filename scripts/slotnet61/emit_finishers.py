"""Compile the three eight-wire finisher lookups to short Boolean formulas."""

from itertools import product
from pathlib import Path

from generate import FIRST_WEIGHTS, PALETTE, SECOND_WEIGHTS, finisher_table, network_options

MODULE = "Rubik.Slotnet61FinisherTables"
SOURCE = Path("Rubik/Slotnet61FinisherTables.lean")


def cube_covers():
    masks = tuple(map(int, PALETTE))
    for literals in product((-1, 0, 1), repeat=8):
        ones = sum(1 << i for i, v in enumerate(literals) if v == 1)
        zeroes = sum(1 << i for i, v in enumerate(literals) if v == 0)
        covered = sum(1 << j for j, m in enumerate(masks) if m & (ones | zeroes) == ones)
        if covered:
            yield covered, [(i, bool(v)) for i, v in enumerate(literals) if v >= 0]


def cover(cubes, wanted):
    candidates = [(mask, clause) for mask, clause in cubes if mask & ~wanted == 0]
    clauses = []
    while wanted:
        mask, clause = max(candidates, key=lambda entry:
                           ((entry[0] & wanted).bit_count(), -len(entry[1])))
        assert mask & wanted
        clauses.append(clause)
        wanted &= ~mask
    return clauses


def rules():
    nets = network_options()
    cubes = list(cube_covers())
    all_masks = (1 << len(PALETTE)) - 1
    for i, (net, weights) in enumerate(zip(
        ("finishFirst", "finishSecond", "finishThird"),
        (FIRST_WEIGHTS[24:], *SECOND_WEIGHTS[1:]),
        strict=True,
    )):
        _, route = finisher_table(nets[net], weights, numeric_order=i == 0)
        circuit = []
        for bit in range(7):
            ones = sum(((int(route[m]) >> bit) & 1) << j for j, m in enumerate(PALETTE))
            pos = cover(cubes, ones)
            neg = cover(cubes, all_masks ^ ones)
            invert = sum(len(c) + 1 for c in neg) + 1 < sum(len(c) + 1 for c in pos)
            circuit.append((invert, neg if invert else pos))
        yield circuit


def lean_bool(value):
    return "true" if value else "false"


def lean_rule(rule):
    invert, clauses = rule
    code = ["[" + ", ".join(f"({i}, {lean_bool(v)})" for i, v in c) + "]" for c in clauses]
    return f"  ⟨{lean_bool(invert)}, [" + ", ".join(code) + "]⟩"


def emit_finishers(output):
    dest = output / SOURCE
    dest.parent.mkdir(parents=True, exist_ok=True)
    declarations = [
        f"def finisher{i} : Finisher.Circuit := [\n"
        + ",\n".join(map(lean_rule, circuit)) + "\n]\n"
        for i, circuit in enumerate(rules())
    ]
    dest.write_text(
        "module\n\npublic import Rubik.Slotnet61LookaheadFinisherCircuit\n"
        "\n@[expose] public section\n\nnamespace Rubik.Cube.Slotnet61.Lookahead\n\n"
        + "\n".join(declarations)
        + "\nend Rubik.Cube.Slotnet61.Lookahead\n",
        encoding="utf-8", newline="\n",
    )
    return SOURCE


def read_counts(directory, phase, width, stages):
    path = directory / f"{phase}-finisher-counts.txt"
    rows = [list(map(int, line.split())) for line in path.read_text(encoding="utf-8").splitlines()]
    if len(rows) != 70 or any(len(row) != stages or any(not 0 <= n <= width for n in row)
                              for row in rows):
        raise ValueError(f"Invalid finisher counts in {path}")
    return rows


def emit_finisher_check(name, circuit, width, size, network, packed_input, target, requests, ones):
    """Check replay and the full vector of requested finisher counts together."""
    expected = [str(size - ones[i] if flip == "true" else ones[i]) for i, flip in requests]
    return f"""noncomputable def {name} : List Nat := {circuit}.word {width} ({packed_input})

def {name}Counts : List Nat := [{", ".join(expected)}]

private theorem {name}Length : {name}.length = 7 :=
  (Finisher.Circuit.word_length _ _ _).trans rfl

private theorem {name}Checked :
    Finisher.check {circuit} {width} ({network}) ({packed_input}) {target}
      {name}Requests {name}Counts = true := by
  decide +kernel
"""
