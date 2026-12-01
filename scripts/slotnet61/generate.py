"""Generate route witnesses for the packed Lean checker.

Run from the project root with Python and NumPy. The checker independently
validates the effect and branch counts of the generated words.
"""

import argparse
from itertools import product
from math import comb
from pathlib import Path
import re

import numpy as np

INF = 1 << 28
PALETTE = np.array([i for i in range(256) if i.bit_count() == 4], dtype=np.uint16)


def network_options():
    definitions = Path("Rubik/Slotnet61Routing.lean").read_text(encoding='utf-8')
    names = ('split24', 'split16', 'finishFirst', 'finishSecond', 'finishThird')
    network = {}
    for name in names:
        code = definitions.split(f'def {name} :', 1)[1].split('\n\ndef ', 1)[0]
        network[name] = [
            [[(int(a), int(b)) for a, b in re.findall(r'\((\d+),\s*(\d+)\)', branch)]
             for branch in re.findall(r'\[([^\[\]]+)\]', line)]
            for line in code.splitlines() if line.strip().startswith('chooseSwaps')
        ]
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

def finisher_table(net, weights):
    table = np.full(256,INF,dtype=np.int32)
    route = np.zeros(256,dtype=np.uint8)
    for bits in product((0,1),repeat=len(net)):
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
            np.broadcast_to(points,marked.shape)[~marked].reshape(-1,8)),axis=1)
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
        assert (np.sort(image[valid],axis=1)==np.arange(16 if both else 8)).all()
        if i:
            image[~valid]=images[0][~valid]
        schedules.append(schedule)
        images.append(image.astype(np.uint8))
    return candidates,schedules,images


def group_out(image, selections):
    onehots=(1<<image.astype(np.uint16))
    return onehots @ selections



def weights():
    code = Path("Rubik/Slotnet61LookaheadRoutes.lean").read_text(encoding="utf-8")
    first = re.search(r"def firstWeights.*?\[(.*?)\]", code, re.S)[1]
    second = re.search(r"def secondWeights.*?\[(.*?)\]", code, re.S)[1]
    finish = code.split("def finisherWeights", 1)[1].split("def finisher", 1)[0]
    rows = [first, second, *re.findall(r"=> \[(.*?)\]", finish)]
    return [list(map(int, re.findall(r"-?\d+", row))) for row in rows]


def selections(width, coarse, ends, cost):
    both = width == 16
    evaluator = Evaluator(width, 8, coarse)
    paths, schedules, images = best_routes(evaluator, coarse, cost[0], width, 8, both)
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


def write_block(path, choices, stages):
    with path.open('wb') as f:
        for stage in range(stages):
            payload = np.packbits(((choices >> stage) & 1).astype(np.uint8), bitorder="little").tobytes()
            f.write(payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--phase", type=int, choices=(24, 16))
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    nets = network_options()
    first, second, a, b, c = weights()
    for width, ends, cost in [(24, ["finishFirst"], [first, a]),
                               (16, ["finishSecond", "finishThird"], [second, b, c])]:
        if args.phase and width != args.phase:
            continue
        n = width + 7 * len(ends)
        totals = [0] * n
        for j, choices in enumerate(selections(width, nets[f"split{width}"], [nets[k] for k in ends], cost)):
            write_block(args.output / f"{width}-{j:02}.bin", choices, n)
            totals = [v + int(np.count_nonzero((choices >> i) & 1)) for i, v in enumerate(totals)]
            print(width, j + 1, "of 70", flush=True)
        print(width, totals, flush=True)


if __name__ == "__main__":
    main()
