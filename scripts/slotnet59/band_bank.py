"""Generate a checked bank indexed by counts of free wires in consecutive bands."""

from functools import partial

from certify import write_module
from windows import relative_key


ENTRIES_PER_MODULE = 96


def wire_bands(permutation):
    labels = [0]
    for i in range(1, 24):
        # Moving wires are singleton bands. Adjacent stationary wires may share a band.
        labels.append(labels[-1] + int(permutation[i] != i or permutation[i - 1] != i - 1))
    image = list(range(24))
    for wire, dest in enumerate(permutation):
        image[labels[wire]] = labels[dest]
    return labels, image


def word(values, width):
    return sum(value << (width * i) for i, value in enumerate(values))


def layout_code(tag, choice, labels, image, tables):
    table_literals = ", ".join(f"0x{word(values, 120):x}" for values in tables)
    return f"""def {tag}Band : Fin 24 → Fin 24 := bandIndex 0x{word(labels, 5):x}
def {tag}Image : Fin 24 → Fin 24 := bandIndex 0x{word(image, 5):x}

def {tag}Layout : WireBands (stage.wirePerm {choice}) where
  band := {tag}Band
  image := {tag}Image
  image_injective := by
    show ∀ u v, {tag}Image u = {tag}Image v → u = v
    decide +kernel
  ordered := by
    show ∀ u v, u ≤ v → {tag}Band u ≤ {tag}Band v
    decide +kernel
  mapsBand := by decide +kernel
  within := by decide +kernel

def {tag}Tables : PackedBands {tag}Layout where
  table := fun i => (#[{table_literals}][i.val]?).getD 0
  checked := by decide +kernel"""


def case_tree(entries, indent):
    pad = " " * indent
    if len(entries) == 1:
        return f"{pad}{entries[0][1]}"
    mid = len(entries) // 2
    return (f"{pad}if key < 0x{entries[mid][0]:x} then\n"
            f"{case_tree(entries[:mid], indent + 2)}\n"
            f"{pad}else\n{case_tree(entries[mid:], indent + 2)}")


def representatives(masks, permutation):
    labels, image = wire_bands(permutation)
    tables = [
        [sum(1 << (5 * labels[start + bit]) for bit in range(4) if not mask & (1 << bit))
         for mask in range(16)]
        for start in range(0, 24, 4)
    ]
    classes = {}
    for mask in masks:
        score = sum(values[(mask >> (4 * nibble)) & 15] for nibble, values in enumerate(tables))
        classes.setdefault(score, mask)
    return labels, image, tables, sorted(classes.items())


def generate(output, stage, bank, direct_bank, masks, permutations):
    write = partial(write_module, output, resume=True, expose=True)
    context = f"{bank}Context"
    blocks = [f"def stage : Rubik.Cube.OneTurnStage := firstStages[{stage - 1}]'(by decide)"]
    choices = []
    for tag, choice, permutation in zip(("off", "on"), ("false", "true"), permutations):
        labels, image, tables, classes = representatives(masks, permutation)
        blocks.append(layout_code(tag, choice, labels, image, tables))
        choices.append((tag, choice, permutation, classes))
    write(context, ["Rubik.Slotnet59BandPicker", direct_bank],
          f"namespace {bank}\n\n" + "\n\n".join(blocks) + f"\n\nend {bank}")

    modules = [context]
    root = []
    for tag, choice, permutation, classes in choices:
        tree = []
        for start in range(0, len(classes), ENTRIES_PER_MODULE):
            part = f"{bank}{tag.capitalize()}Part{start // ENTRIES_PER_MODULE:03}"
            entries, lines = [], []
            for index, (key, mask) in enumerate(classes[start:start + ENTRIES_PER_MODULE]):
                diagram = f"diagram{index}"
                name = f"rule{index}"
                wires = ", ".join(map(str, relative_key(mask, permutation)))
                lines.append(f"""def {diagram} : VerifiedShuffle :=
  ({direct_bank}.verifiedBankLookup [{wires}]).get (by decide +kernel)

def {name} : NumericBandEntry stage {choice} {tag}Tables where
  key := 0x{key:x}
  representative := {mask}#24
  weight := by decide +kernel
  represents := by decide +kernel
  diagram := {diagram}
  sameWires := by decide +kernel""")
                entries.append((key, f"some {name}"))
            lines.append(f"""def lookup (key : Nat) : Option (NumericBandEntry stage {choice} {tag}Tables) :=
{case_tree(entries, 2)}""")
            write(part, [context],
                  f"namespace {part}\n\nopen {bank}\n\n" + "\n\n".join(lines) + f"\n\nend {part}")
            modules.append(part)
            tree.append((classes[start][0], f"{part}.lookup key"))
        root.append(f"""def {tag}Rules : NumericBandChoice stage {choice} where
  layout := {tag}Layout
  tables := {tag}Tables
  lookup := fun key =>
{case_tree(tree, 4)}""")

    root.append("""def rules : (choice : Bool) → NumericBandChoice stage choice
  | false => offRules
  | true => onRules

def picker : SwitchPicker := numericBandPicker stage rules""")
    write(bank, modules, f"namespace {bank}\n\n" + "\n\n".join(root) + f"\n\nend {bank}")
    return [*modules, bank]
