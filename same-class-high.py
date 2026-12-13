"""Exact bounded margins of high axes in a single parity-cut class."""
from functools import cache
from collections import defaultdict
from pathlib import Path
from runpy import run_path

prior = run_path(str(Path(__file__).with_name("size130-mixed-six-replay.py")))
project = cache(prior["project"])
glue = prior["glue"]


def joins(facets):
    if any(not f for f in facets):
        return
    order = sorted(range(len(facets)), key=lambda j: len(facets[j]))
    first = order[0]
    indices = {}
    for j in order[1:]:
        table_index = defaultdict(list)
        for table in facets[j]:
            table_index[project(table, first-(j<first))].append(table)
        indices[j] = table_index
    picked = [None]*len(facets)

    def extend(position):
        if position == len(order):
            yield tuple(picked)
            return
        j = order[position]
        key = project(picked[first], j-(first<j))
        for table in indices[j].get(key, ()):
            if all(project(table, i-(j<i)) == project(picked[i], j-(i<j))
                   for i in order[1:position]):
                picked[j] = table
                yield from extend(position+1)

    for table in facets[first]:
        picked[first] = table
        yield from extend(1)


glue.__globals__["joins"] = joins
caps = {4:17, 5:9, 6:5, 7:3, 8:2, 9:1}


def partitions(size, greatest=4):
    if size == 0:
        yield ()
    for first in range(min(greatest, size), 0, -1):
        for rest in partitions(size-first, first):
            yield (first, *rest)


@cache
def profiles(labels):
    size = len(labels)
    parts = set(labels)
    if size == 3:
        table = [33]*8
        for label in parts:
            word = sum(1 << j for j in range(3) if labels[j] != label)
            table[word]-=2
        table[-1]-=2*(6-len(parts))
        return [tuple(table)]
    facets = []
    for j in range(size):
        remaining = labels[:j]+labels[j+1:]
        canonical = dict.fromkeys(remaining)
        renaming = {label: k for k, label in enumerate(canonical)}
        facets.append(profiles(tuple(renaming[label] for label in remaining)))
    return glue(size, facets, caps[size])


if __name__ == "__main__":
    import sys
    size=int(sys.argv[1])
    for p in partitions(size):
        labels=tuple(i for i,count in enumerate(p) for _ in range(count))
        n=len(profiles(labels))
        print(p, n, flush=True)
