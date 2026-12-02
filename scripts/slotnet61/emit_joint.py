"""Emit the joint-policy prefix and suffix certificate modules."""

from pathlib import Path
import re
import subprocess

import numpy as np

from generate_joint import OPTIONS, PALETTES, ROOTS, TAIL_MASKS

NAMESPACE = "Rubik.Cube.Slotnet61.Lookahead.JointCertified"
MODULE = "Rubik.Slotnet61JointCertificate"
SPLIT_BITS = 24
PREFIX_COUNTS = SPLIT_BITS + 1
FIELD_WIDTH = 32 * (1 << 16)
RECIPE_WIDTH = 11328


def header(imports, *, packet=False):
    lines = ["module", "", *(f"public import {name}" for name in imports)]
    if packet:
        lines.append("meta import Rubik.Slotnet61LookaheadPacket")
    return "\n".join(lines) + f"""

@[expose] public section
namespace {NAMESPACE}
open Rubik.PackedDigits Finset

set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option pp.maxSteps 1000
"""


def write_module(source, name, contents):
    path = Path(*name.split(".")).with_suffix(".lean")
    dest = source / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(contents + f"\nend {NAMESPACE}\n", encoding="utf-8", newline="\n")
    return path


def packed_literal(path, width, count):
    return f'choice_packet% "{path.as_posix()}" {width} {count}'


def lean_list(items):
    return "[" + ", ".join(str(x).lower() for x in items) + "]"


def complements():
    params = Path("Rubik/Slotnet61LookaheadJointParameters.lean").read_text(encoding="utf-8")
    return {
        int(i): boolean == "true"
        for i, boolean in re.findall(r"\| (\d+) => ⟨[^⟩]+, (true|false)⟩", params)
    }


class PrefixInputs:
    def __init__(self, work, block_rows=2):
        self.work = work
        self.block_rows = block_rows
        self.words, self.tips, scores, self.masks = [
            np.fromstring(line, sep=" ", dtype=np.int64)
            for line in (work / "scoring.txt").read_text(encoding="ascii").splitlines()
        ]
        all_mask = (1 << 16) - 1
        feature_mask = len(scores) - 1
        # Simultaneously shift and divide the integer objective by four.
        assert np.all((scores - scores.min()) % 4 == 0)
        self.scores = ((scores - scores.min()) // 4)[np.arange(all_mask + 1) & feature_mask]
        self.valid = np.zeros(all_mask + 1, dtype="<u4")
        self.valid[self.masks] = 1 << 31
        self.palette = np.array([i for i in range(256) if i.bit_count() == 4], dtype=np.uint64)
        self.raw = np.memmap(work / "first-routes.bin", dtype=np.uint8, mode="r").reshape(ROOTS, OPTIONS, 28)
        self.penalty = abs(int(self.words[SPLIT_BITS])) * 2450
        self.flipped = complements()

    def scatter_masks(self, width):
        positions = np.arange(TAIL_MASKS, dtype=np.int64)
        destination = (32 // width) * self.masks
        distances = destination - positions
        steps = int(distances.max()).bit_length()
        path = self.work / f"scatter-masks-{width}.bin"
        dtype = np.dtype(f"<u{width // 8}")
        with path.open("wb") as output:
            for bit in range(steps - 1, -1, -1):
                moving = (distances & (1 << bit)) != 0
                mask = np.zeros(FIELD_WIDTH // width, dtype=dtype)
                mask[positions[moving]] = np.iinfo(dtype).max
                output.write(mask.tobytes())
                positions[moving] += 1 << bit
        assert np.array_equal(positions, destination)
        return packed_literal(path, FIELD_WIDTH, steps)

    def emit_base(self, source):
        scores = self.work / "packed-score.bin"
        valid = self.work / "packed-valid.bin"
        self.scores.astype("<u4").tofile(scores)
        self.valid.tofile(valid)
        result = header(["Rubik.Slotnet61LookaheadPackedRecipe"], packet=True)
        result += f"""
def scores : Nat := ({packed_literal(scores, FIELD_WIDTH, 1)}).head!
def valid : Nat := ({packed_literal(valid, FIELD_WIDTH, 1)}).head!
def penalty : Nat := {self.penalty}
noncomputable def scatter16 : List Nat := {self.scatter_masks(16)}
noncomputable def scatter32 : List Nat := {self.scatter_masks(32)}

theorem valid_bit (i : TailLane) :
    valid.testBit (guardLane i) = decide ((BitVec.ofFin i).cpop.toNat = 8) := by
  suffices h : valid = tailGuards by rw [h, tailGuards_bit]
  decide +kernel
"""
        return write_module(source, f"{MODULE}.Base", result)

    def root_recipe(self, index):
        entries = []
        costs = []
        signatures = np.zeros(PALETTES, dtype=np.uint64)
        for r, record in enumerate(self.raw[index]):
            word = int.from_bytes(record[:4], byteorder="little")
            if word == 0xffffffff:
                break
            dest = record[4:]
            costs.append(sum(int(self.words[s]) * 2450 for s in range(SPLIT_BITS) if word >> s & 1))
            tip_mask = sum(((self.palette >> j) & 1) << int(dest[j]) for j in range(8))
            tip = self.tips[tip_mask]
            signatures |= (((tip & 1) == (self.words[SPLIT_BITS] > 0)).astype(np.uint64)) << r
            finish = [sum(int(bool(n >> j & 1)) << k for k, n in enumerate(tip)) for j in range(7)]
            entries.append((word, finish, tail_swaps(dest[8:])))
        offset = min(costs)
        proposals = [
            pack_proposal(word, finish, swaps, cost - offset)
            for (word, finish, swaps), cost in zip(entries, costs, strict=True)
        ]
        groups = sorted(set(map(int, signatures)))
        classes = 0
        palettes = [0] * len(groups)
        for j, signature in enumerate(signatures):
            g = groups.index(signature)
            palettes[g] |= 1 << j
            classes |= g << (7 * j)
        ingredients = len(proposals) | (len(groups) << 4) | (classes << 11)
        for i, proposal in enumerate(proposals):
            ingredients |= proposal << (501 + 670 * i)
        for i, (palettes_in_group, signature) in enumerate(zip(palettes, groups, strict=True)):
            ingredients |= (palettes_in_group | (signature << 70)) << (5861 + 78 * i)
        return ingredients.to_bytes(RECIPE_WIDTH // 8, "little")

    def emit_window(self, source, start, end):
        tag = f"Window{start:06}"
        starts = list(range(start, end, self.block_rows))
        record_path = self.work / f"blocks-{start:06}-{end:06}.bin"
        subprocess.run([
            str((self.work / "count_windows.exe").resolve()), str(self.work / "scoring.txt"),
            str(self.work / "first-routes.bin"), str(start), str(end), str(self.block_rows), str(record_path)
        ], check=True)
        dtype = np.dtype([("first", "<u8", (31,)), ("tail", "<u2", (TAIL_MASKS,))])
        records = np.fromfile(record_path, dtype=dtype)
        assert len(records) == len(starts)
        block_path = self.work / f"window-blocks-{start:06}.bin"
        total_path = self.work / f"window-total-{start:06}.bin"
        recipes_path = self.work / f"window-recipes-{start:06}.bin"
        with recipes_path.open("wb") as stream:
            for index in range(start, end):
                stream.write(self.root_recipe(index))
        records["tail"].tofile(block_path)
        records["tail"].sum(axis=0).astype("<u4").tofile(total_path)
        result = header([f"{MODULE}.Base"], packet=True)
        result += f"""
noncomputable def {tag}PackedRecipes : List Nat := {packed_literal(recipes_path, RECIPE_WIDTH, end - start)}
noncomputable def {tag}Tails : List Nat := {packed_literal(block_path, 16 * TAIL_MASKS, len(starts))}
noncomputable def {tag}Tail : Nat :=
  scatterPackedFields 32 scatter32 ({packed_literal(total_path, 32 * TAIL_MASKS, 1)}).head!
"""
        names = []
        total_first = 0
        for i, (lo, record) in enumerate(zip(starts, records, strict=True)):
            hi = min(lo + self.block_rows, end)
            count = (hi - lo) * TAIL_MASKS * PALETTES
            first = [int(x) for x in record["first"][:PREFIX_COUNTS]]
            first = sum((count - x if self.flipped.get(j, False) else x) << (64 * j)
                        for j, x in enumerate(first))
            total_first += first
            name = f"{tag}Block{i:02}"
            names.append(name)
            result += self.block_source(tag, name, i, lo - start, lo, hi, first)
        result += f"""
noncomputable def {tag}Joined : CheckedPrefixWindow valid {start} {end - start} :=
  {append_windows(names)}

theorem {tag}FirstEq : {tag}Joined.first = {total_first} := by decide +kernel
theorem {tag}TailEq : {tag}Joined.tail = {tag}Tail := by decide +kernel

noncomputable def {tag} : CheckedPrefixWindow valid {start} {end - start} :=
  {tag}Joined.withSums {total_first} {tag}Tail {tag}FirstEq {tag}TailEq
"""
        record_path.unlink()
        return write_module(source, f"{MODULE}.{tag}", result)

    def block_source(self, tag, name, index, offset, start, end, first):
        return f"""
noncomputable def {name}Recipes : List PrefixRecipe :=
  (({tag}PackedRecipes.drop {offset}).take {end - start}).map PrefixRecipe.decode

noncomputable def {name}Tail : Nat := scatterPackedFields 16 scatter16 ({tag}Tails[{index}]?.getD 0)

theorem {name}Check :
    prefixCensusCheck scores penalty valid {start} {name}Recipes {first} {name}Tail = true := by
  decide +kernel

noncomputable def {name} : CheckedPrefixWindow valid {start} {end - start} :=
  CheckedPrefixWindow.ofCheck scores penalty valid {start} {end - start}
    {name}Recipes rfl {first} {name}Tail {name}Check
"""


def pack_proposal(word, finish, swaps, cost):
    assert len(finish) == 7 and len(swaps) <= 15 and 0 <= cost < (1 << 32)
    fields = word | (len(swaps) << 514) | (cost << 638)
    for i, acts in enumerate(finish):
        fields |= acts << (24 + 70 * i)
    for i, (a, b) in enumerate(swaps):
        fields |= (a | (b << 4)) << (518 + 8 * i)
    return fields


def tail_swaps(destination):
    target = np.argsort(destination).tolist()
    current = list(range(16))
    swaps = []
    for j, k in enumerate(target):
        if current[j] != k:
            m = current.index(k)
            swaps.append((j, m))
            current[j], current[m] = current[m], current[j]
    return swaps


def emit_tail(work, packets, source):
    mass = np.fromstring((work / "full-count.txt").read_text(encoding="ascii").splitlines()[2],
                         dtype=np.int64, sep=" ")
    packed_mass = work / "full-packed-mass.bin"
    mass.astype("<u4").tofile(packed_mass)
    support = [i for i in range(1 << 16) if i.bit_count() == 8]
    mass = mass[support]
    width = int(mass.max()).bit_length()
    planes = work / "mass-planes.bin"
    np.packbits((mass[None, :] >> np.arange(width)[:, None]) & 1,
                axis=1, bitorder="little").tofile(planes)
    flags = [complements().get(31 + stage, False) for stage in range(30)]
    contents = header([f"{MODULE}.Base"], packet=True) + f"""
def expectedMass : Nat := ({packed_literal(packed_mass, FIELD_WIDTH, 1)}).head!
def massPlanes : List Nat := {packed_literal(planes, TAIL_MASKS, width)}
def massBit (i : Fin {width}) : Nat := massPlanes[i.val]?.getD 0
def tailComplement : List Bool := {lean_list(flags)}

"""
    yield write_module(source, f"{MODULE}.Mass", contents)

    block_size = 128
    blocks = (TAIL_MASKS + block_size - 1) // block_size
    contents = header([f"{MODULE}.Mass", "Mathlib.Tactic"]) + f"""
private def massBlockCheck (block : Nat) : Bool :=
  (List.range' ({block_size} * block) {block_size}).all fun i =>
    if hi : i < coarseSecondSize then
      ((expectedMass >>> (32 * (tailLane ⟨i, hi⟩).val)) % 2 ^ 32) ==
        ∑ b : Fin {width}, if (massBit b).testBit i then 2 ^ b.val else 0
    else true
"""
    contents += "\n".join(
        f"private theorem massBlock{block} : massBlockCheck {block} = true := by decide +kernel"
        for block in range(blocks)
    )
    contents += f"""

private theorem massBlocks (block : Fin {blocks}) : massBlockCheck block.val = true := by
  fin_cases block
"""
    contents += "\n".join(f"  · exact massBlock{block}" for block in range(blocks))
    contents += f"""

theorem expectedMass_digit (h : CoarseTail) :
    digit 32 (tailLane h).val expectedMass =
      ∑ b : Fin {width}, if (massBit b).testBit h.val then 2 ^ b.val else 0 := by
  have hh := h.isLt
  have block_lt : h.val / {block_size} < {blocks} := by
    change h.val < {TAIL_MASKS} at hh
    omega
  have member : h.val ∈ List.range' ({block_size} * (h.val / {block_size})) {block_size} := by
    rw [List.mem_range'_1]
    omega
  have checked := List.all_eq_true.mp (massBlocks ⟨h.val / {block_size}, block_lt⟩) h.val member
  simpa [digit, Nat.shiftRight_eq_div_pow, hh] using checked
"""
    yield write_module(source, f"{MODULE}.MassChecked", contents)
    names, totals = [], []
    for j in range(PALETTES):
        name = f"Second{j:02}"
        names.append(name)
        file = packets / f"16-{j:02}.bin"
        lanes = PALETTES * TAIL_MASKS
        raw = np.fromfile(file, dtype=np.uint8).reshape(30, (lanes + 7) // 8)
        bits = np.unpackbits(raw, axis=1, count=lanes, bitorder="little")
        weighted = bits.reshape(30, PALETTES, TAIL_MASKS).sum(axis=1) @ mass
        total = [int(PALETTES * mass.sum() - n if flip else n)
                 for n, flip in zip(weighted, flags, strict=True)]
        totals.append(lean_list(total))
        contents = header([f"{MODULE}.Mass", "Mathlib.Tactic"], packet=True) + f"""
def {name}Choices : List Nat := {packed_literal(file, lanes, 30)}

private theorem {name}Plane0 :
    runPacked secondPacketSize secondPacketStages {name}Choices (secondInitial {j} (fun i => i < 2)) =
      targetPlanes secondPacketSize ((fun i => i < 2) ∘ secondPacketTarget) := by decide +kernel

private theorem {name}Plane1 :
    runPacked secondPacketSize secondPacketStages {name}Choices (secondInitial {j} (fun i => i == 0)) =
      targetPlanes secondPacketSize ((fun i => i == 0) ∘ secondPacketTarget) := by decide +kernel

private theorem {name}Plane2 :
    runPacked secondPacketSize secondPacketStages {name}Choices (secondInitial {j} (fun i => i == 2)) =
      targetPlanes secondPacketSize ((fun i => i == 2) ∘ secondPacketTarget) := by decide +kernel

theorem {name}Valid : secondPacketCheck {j} {name}Choices = true :=
  secondPacketCheck_intro (j := {j}) (acts := {name}Choices) rfl
    {name}Plane0 {name}Plane1 {name}Plane2

private def {name}Expected : List Nat := {lean_list(total)}
"""
        for i, n in enumerate(total):
            contents += f"""
private theorem {name}Stage{i} :
    weightedTailPacket {name}Choices {i} (tailComplement[{i}]?.getD false) massBit = {n} := by
  decide +kernel
"""
        contents += f"""
private theorem {name}CountAt (i : Fin 30) :
    weightedTailPacket {name}Choices i.val (tailComplement[i.val]?.getD false) massBit =
      {name}Expected[i.val]?.getD 0 := by
  fin_cases i
"""
        contents += chr(10).join(f"  · exact {name}Stage{i}" for i in range(30))
        contents += f"""

theorem {name}Count :
    (List.range 30).map (fun i => weightedTailPacket {name}Choices i
      (tailComplement[i]?.getD false) massBit) = {lean_list(total)} := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hj
  have hstage : i < 30 := by simpa using hi
  simpa only [List.getElem_map, List.getElem_range, {name}Expected,
    List.getElem?_eq_getElem hj, Option.getD_some] using {name}CountAt ⟨i, hstage⟩
"""
        yield write_module(source, f"{MODULE}.{name}", contents)
    cases = lambda suffix: "\n".join(f"  · exact {name}{suffix}" for name in names)
    contents = header([f"{MODULE}.{name}" for name in names] + ["Mathlib.Tactic"])
    contents += """
noncomputable def jointSecondChoices (j : Palette) : List Nat :=
  match j.val with
"""
    contents += "\n".join(f"  | {j} => {name}Choices" for j, name in enumerate(names))
    contents += f"""
  | _ => []

theorem jointSecondValid (j : Palette) : secondPacketCheck j.val (jointSecondChoices j) = true := by
  fin_cases j
{cases('Valid')}

def secondPacketTotals : List (List Nat) := [{", ".join(totals)}]

private theorem checkedSecondPackets (j : Palette) :
    (List.range 30).map (fun i => weightedTailPacket (jointSecondChoices j) i
      (tailComplement[i]?.getD false) massBit) = secondPacketTotals[j.val]?.getD [] := by
  fin_cases j
{cases('Count')}

private theorem checkedSecondCount (j : Palette) (i : Nat) (hi : i < 30) :
    weightedTailPacket (jointSecondChoices j) i (tailComplement[i]?.getD false) massBit =
      ((secondPacketTotals[j.val]?.getD [])[i]?.getD 0) := by
  have h := congrArg (fun l : List Nat => l[i]?.getD 0) (checkedSecondPackets j)
  simpa only [List.getElem?_map, List.getElem?_range, hi, ↓reduceIte,
    Option.map_some, Option.getD_some] using h

theorem jointSecondCounts (i : Fin 61) (hi : 31 ≤ i.val)
    (active : (jointParameters i).limit < (jointParameters i).width) :
    weightedTailCount jointSecondChoices (i.val - 31) (jointParameters i).complement massBit ≤
      (jointParameters i).numerator := by
  have hf := (by decide +kernel : ∀ i : Fin 61, 31 ≤ i.val →
      (jointParameters i).limit < (jointParameters i).width →
      (jointParameters i).complement = tailComplement[i.val - 31]?.getD false) i hi active
  rw [weightedTailCount_by_packets, hf]
  simp_rw [checkedSecondCount _ _ (show i.val - 31 < 30 by omega)]
  exact (by decide +kernel : ∀ i : Fin 61, 31 ≤ i.val →
      (jointParameters i).limit < (jointParameters i).width →
      (∑ j : Palette, ((secondPacketTotals[j.val]?.getD [])[i.val - 31]?.getD 0)) ≤
        (jointParameters i).numerator) i hi active
"""
    yield write_module(source, f"{MODULE}.Second", contents)


def append_windows(names):
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return f"({append_windows(names[:middle])}).append ({append_windows(names[middle:])})"


def emit_prefix_join(work, source, windows):
    fanout = 16
    totals = {name: work / f"window-total-{start:06}.bin" for start, _, name in windows}
    while len(windows) > 1:
        joined = []
        for offset in range(0, len(windows), fanout):
            group = windows[offset:offset + fanout]
            if len(group) == 1:
                joined.append(group[0])
                continue
            start, end = group[0][0], group[-1][1]
            names = [name for _, _, name in group]
            name = f"Span{start:06}To{end:06}"
            total = np.zeros(TAIL_MASKS, dtype=np.uint64)
            for child in names:
                total += np.fromfile(totals[child], dtype="<u4")
            assert (total < (1 << 32)).all()
            path = work / f"{name}-total.bin"
            total.astype("<u4").tofile(path)
            totals[name] = path
            contents = header([f"{MODULE}.{child}" for child in names], packet=True)
            contents += f"""
noncomputable def {name}Joined : CheckedPrefixWindow valid {start} {end - start} :=
  {append_windows(names)}

noncomputable def {name}Tail : Nat :=
  scatterPackedFields 32 scatter32 ({packed_literal(path, 32 * TAIL_MASKS, 1)}).head!

theorem {name}TailEq : {name}Joined.tail = {name}Tail := by decide +kernel

noncomputable def {name} : CheckedPrefixWindow valid {start} {end - start} :=
  {name}Joined.withSums {name}Joined.first {name}Tail rfl {name}TailEq
"""
            yield write_module(source, f"{MODULE}.{name}", contents)
            joined.append((start, end, name))
        windows = joined
    start, end, name = windows[0]
    assert (start, end) == (0, ROOTS)
    contents = header([f"{MODULE}.{name}"]) + f"""
noncomputable def jointPrefix : CheckedPrefixWindow valid 0 firstPacketSize := {name}
"""
    yield write_module(source, f"{MODULE}.Prefix", contents)


def emit_certified(source):
    path = Path("Rubik/Slotnet61LookaheadJointCertified.lean")
    dest = source / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(Path(__file__).with_name("JointCertified.lean").read_bytes())
    return path
