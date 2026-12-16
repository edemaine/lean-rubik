"""Generate route witnesses for the packed Lean checker.

Run from the project root with Python, NumPy and a C++20 compiler. The checker independently
validates the effect and branch counts of the generated words.
"""

import argparse
from itertools import product
from math import comb
import os
from pathlib import Path
import re
import subprocess

import numpy as np
from group_second import write_block, write_grouped_second

INF = 1 << 28
PALETTE = np.array([i for i in range(256) if i.bit_count() == 4], dtype=np.uint16)


# We score the eight opening switches together with the suffix. A cut that
# has several suffix routes can still need a costly opening choice for a
# particular palette. The weights approximate log2(off count / on count)
# in units of 1/10000 bit. Only the resulting words enter the proof.
FIRST_SPLITTER_WEIGHTS = [
    -130357, -74936, 40069, -21092, -10793, 2284, -5504, -285,
    67, 293, -127, 347, -79, 36, 197, 142,
    -307, 11, -358, -196, -153, -455, -261, -229,
]
SECOND_WEIGHTS = (
    [26662, 12180, 5457, 1548, 8, -63, 238, 108, -31, 2, -127, 154, 19, 20, -2, -6],
    [-62386, 9, -6, -24, 13, 0, 0],
    [-62285, 16, 9, 12, 4, 0, 0],
)


def network_options():
    definitions = Path("Rubik/Slotnet61Routing.lean").read_text(encoding='utf-8')
    refined = Path("Rubik/Slotnet61LookaheadSplitter.lean").read_text(encoding="utf-8")

    def read(source, name):
        code = source.split(f'def {name} :', 1)[1].split('\n\n', 1)[0]
        return [
            [[(int(a), int(b)) for a, b in re.findall(r'\((\d+),\s*(\d+)\)', branch)]
             for branch in re.findall(r'\[([^\[\]]+)\]', line)]
            for line in code.splitlines() if line.strip().startswith('chooseSwaps')
        ]

    network = {name: read(definitions, name)
               for name in ('split24', 'finishFirst', 'finishSecond', 'finishThird')}
    network['refinedSplit24'] = read(refined, 'refinedSplit24')
    network['refinedSplit16'] = read(refined, 'refinedSplit16')
    for name, length in [('finishFirst', 7), ('finishSecond', 5), ('finishThird', 5)]:
        changes = read(refined, 'refined' + name[0].upper() + name[1:])
        if len(changes) != length:
            raise ValueError(f"Expected {length} replacement stages in {name}")
        network[name][:length] = changes
    return network


def permute(x, swaps):
    for a, b in swaps:
        changed = ((x >> a) ^ (x >> b)) & 1
        x = x ^ (changed << a) ^ (changed << b)
    return x


class Evaluator:
    def __init__(self, width, weight, network):
        self.length = len(network)
        self.population = comb(width, weight)
        self.transitions = []
        reachable = np.array([(1 << weight)-1], dtype=np.uint32)
        for off, on in reversed(network):
            previous = np.union1d(permute(reachable, off[::-1]), permute(reachable, on[::-1]))
            step = []
            for moves in (off, on):
                images = permute(previous, moves)
                idx = np.searchsorted(reachable, images)
                clipped = np.minimum(idx, len(reachable)-1)
                step.append(np.where(reachable[clipped] == images, idx, len(reachable)).astype(np.int32))
            self.transitions.append((step, len(reachable)))
            reachable = previous
        self.transitions.reverse()
        assert len(reachable) == self.population, (width, weight, len(reachable))
        self.initial = reachable

def finisher_table(net, weights, numeric_order=False):
    table = np.full(256,INF,dtype=np.int32)
    route = np.zeros(256,dtype=np.uint8)
    if numeric_order:
        words = (tuple((word >> i) & 1 for i in range(len(net))) for word in range(1 << len(net)))
    else:
        words = product((0, 1), repeat=len(net))
    for bits in words:
        x=15
        for step,b in reversed(list(zip(net,bits))):
            x=permute(x,step[b][::-1])
        cost=sum(w*b for w,b in zip(weights,bits))
        if cost<table[x]:
            table[x]=cost
            route[x]=sum(b<<i for i,b in enumerate(bits))
    assert np.all(table[PALETTE]<INF)
    return table,route


def best_routes(evaluator, net, splitter_weights, width, k, both):
    cost=np.full((2,k),INF,dtype=np.int32)
    cost[0,0]=0
    choices=[]
    for ((off,on), _), w in zip(reversed(evaluator.transitions),splitter_weights[::-1]):
        a=cost[off]
        b=cost[on]
        b=np.where(b>=INF,INF,b+w)
        value=np.concatenate((a,b),axis=1)
        top=np.argsort(value,axis=1,kind='stable')[:,:k]
        choices.append(top.astype(np.uint8))
        cost=np.concatenate((np.take_along_axis(value,top,axis=1),
                             np.full((1,k),INF,dtype=np.int32)))
    choices.reverse()
    candidates=cost[:-1].copy()
    assert (candidates[:,0]<INF).all()
    masks=evaluator.initial
    points=np.arange(width,dtype=np.uint8)
    marked=((masks[:,None]>>points)&1).astype(bool)
    initial_marked=np.broadcast_to(points,marked.shape)[marked].reshape(-1,8)
    if both:
        initial_marked=np.concatenate((initial_marked,
            np.broadcast_to(points,marked.shape)[~marked].reshape(-1,width-8)),axis=1)
    perms=[]
    for stage in net:
        choices_perm=[]
        for word in stage:
            p=points.copy()
            for a,b in word:
                p=np.where(p==a,b,np.where(p==b,a,p))
            choices_perm.append(p)
        perms.append(choices_perm)
    schedules=[]
    images=[]
    root=np.arange(len(masks))
    for i in range(k):
        idx=root.copy()
        rank=np.full(len(masks),i)
        schedule=np.zeros(len(masks),dtype=np.uint32)
        image=initial_marked.copy()
        for j, (((off,on), n), perms_j) in enumerate(zip(evaluator.transitions,perms)):
            rec=choices[j][idx,rank]
            alt=rec>=k
            schedule|=(alt.astype(np.uint32)<<j)
            image=np.where(alt[:,None],perms_j[1][image],perms_j[0][image])
            idx=np.minimum(np.where(alt,on[idx],off[idx]),n-1)
            rank=rec%k
        valid=candidates[:,i]<INF
        assert (np.sort(image[valid],axis=1)==np.arange(width if both else 8)).all()
        if i:
            image[~valid]=images[0][~valid]
        schedules.append(schedule)
        images.append(image.astype(np.uint8))
    return candidates,schedules,images


def group_out(image, selections):
    onehots=(1<<image.astype(np.uint16))
    return onehots @ selections



def selections(width, coarse, ends, cost, limit):
    both = width == 16
    evaluator = Evaluator(width, 8, coarse)
    paths, schedules, images = best_routes(evaluator, coarse, cost[0], width, limit, both)
    picks = ((PALETTE[None, :] >> np.arange(8, dtype=np.uint16)[:, None]) & 1)
    tables = [finisher_table(net, w) for net, w in zip(ends, cost[1:])]
    end = [np.stack([group_out(image[:, :8], picks) for image in images], axis=1)]
    if both:
        end.append(np.stack([group_out(image[:, 8:] - 8, picks) for image in images], axis=1))
    routes = np.stack(schedules, axis=1)
    rows = np.arange(evaluator.population)
    for y in range(70):
        result = []
        for z in range(70 if both else 1):
            outputs = [end[0][:, :, y]]
            if both:
                outputs.append(end[1][:, :, z])
            scores = paths.copy()
            for (finish_cost, _), outputs_i in zip(tables, outputs):
                scores += finish_cost[outputs_i]
            best = scores.argmin(axis=1)
            chosen = routes[rows, best]
            for i, ((_, finish_word), outputs_i) in enumerate(zip(tables, outputs)):
                chosen |= finish_word[outputs_i[rows, best]].astype(np.uint32) << (len(coarse) + 7*i)
            result.append(chosen)
        yield np.concatenate(result)


def emit_first(output, nets, grouped=False):
    source = Path(__file__).with_name("generate_first.cpp")
    executable = (output / "generate_first.exe").resolve()
    subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20",
                    str(source), "-o", str(executable)], check=True)
    inputs = []
    for name, width in [("refinedSplit24", 24), ("finishFirst", 8)]:
        for stage in nets[name]:
            for branch in stage:
                sources = list(range(width))
                for a, b in branch:
                    sources[a], sources[b] = sources[b], sources[a]
                inputs.extend(sources)
    inputs.extend(FIRST_SPLITTER_WEIGHTS)
    command = [str(executable), str(output.resolve())]
    if grouped:
        command.append("--grouped")
    subprocess.run(command,
                   input=" ".join(map(str, inputs)), text=True, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--phase", type=int, choices=(24, 16))
    parser.add_argument("--grouped-first", action="store_true")
    parser.add_argument("--grouped-second", action="store_true")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    nets = network_options()
    if args.phase != 16:
        emit_first(args.output, nets, args.grouped_first)
        print("Generated the 24-wire packets", flush=True)
    if args.phase != 24:
        ends = [nets["finishSecond"], nets["finishThird"]]
        splitter = nets["refinedSplit16"]
        packets = selections(16, splitter, ends, SECOND_WEIGHTS, 32)
        if args.grouped_second:
            write_grouped_second(args.output, packets, splitter)
            print("Generated the grouped 16-wire packets", flush=True)
        else:
            for j, choices in enumerate(packets):
                write_block(args.output / f"16-{j:02}.bin", choices, 30)
                print(16, j + 1, "of 70", flush=True)


if __name__ == "__main__":
    main()
