"""Replay the six-coordinate capacity test for high axes in both cut classes."""
from collections import Counter
from itertools import combinations


def table3(axes, colors, high):
    counts = [None]*8
    for i in range(3):
        pivot = axes[i]
        others = [j for j in range(3) if j != i]
        if len({colors[j] for j in axes}) == 1:
            deficit = sum(1 << j for j in others if high[axes[j]] == high[pivot])
            section = {x: 31 if x == deficit else 33 for x in range(8) if not (x >> i & 1)}
        else:
            section = {}
            for x in range(8):
                if x >> i & 1:
                    continue
                absolute = [(x >> j & 1)^high[axes[j]] for j in range(3)]
                bit = 1
                for j in range(3):
                    a, b = [k for k in range(3) if k != j]
                    bit ^= (colors[axes[a]] ^ colors[axes[b]])*absolute[j]
                section[x] = 32+bit
        for x, entry in section.items():
            if counts[x] is not None and counts[x] != entry:
                return []
            counts[x] = entry
    counts[-1] = 252-sum(counts[:-1])
    if not 0 <= counts[-1] <= 33:
        return []
    return [tuple(counts)]


def drop(x, j):
    return (x & ((1 << j)-1)) | ((x >> (j+1)) << j)


def project(table, j):
    low = (1 << j)-1
    return tuple(table[(x & low) | ((x & ~low) << 1)] +
                 table[((x & low) | ((x & ~low) << 1)) ^ (1 << j)]
                 for x in range(len(table)//2))


def joins(facets, picked=()):
    j = len(picked)
    if j == len(facets):
        yield picked
        return
    for table in facets[j]:
        if all(project(table, i) == project(other, j-1) for i, other in enumerate(picked)):
            yield from joins(facets, (*picked, table))


def glue(size, facets, cap):
    tables = []
    for options in joins(facets):
        for origin in range(cap+1):
            cells = [origin]
            for x in range(1, 1 << size):
                j = (x & -x).bit_length()-1
                value = options[j][drop(x,j)] - cells[x ^ (1 << j)]
                if not 0 <= value <= cap:
                    break
                cells.append(value)
            if len(cells) == 1 << size and all(
                cells[x]+cells[x ^ (1 << j)] == options[j][drop(x,j)]
                for j in range(size) for x in range(1 << size) if not (x >> j & 1)
            ) and all(
                ((size % 2)*cells[x]+sum(cells[x ^ (1 << j)] for j in range(size))) % 2 == 0
                for x in range(1 << size)
            ):
                tables.append(tuple(cells))
    return tables


def run(colors, high):
    candidates = {}
    for size, cap in ((3,33),(4,17),(5,9),(6,5),(7,3),(8,2))[:len(colors)-2]:
        for axes in combinations(range(len(colors)),size):
            if size == 3:
                candidates[axes] = table3(axes,colors,high)
            else:
                candidates[axes] = glue(size, [candidates[axes[:j]+axes[j+1:]]
                                               for j in range(size)], cap)
    return len(candidates[tuple(range(len(colors)))])


if __name__ == "__main__":
    for total in (6, 7):
        for first in (1, 2, 3):
            second = total-first
            colors = (0,)*first+(1,)*second
            hist = Counter()
            # Phase-preserving flips of the two entire classes normalize
            # each number of high-bit ones to at most half its class size.
            # A class with >=3 high axes must have uniform high bits.
            for a in (range(2) if first == 2 else (0,)):
                high = (0,)*(first-a)+(1,)*a+(0,)*second
                n = run(colors, high)
                hist[n] += 1
                if n:
                    print("survivor", (first,second), "ones", a, "profiles", n, flush=True)
            print((first,second), dict(hist), flush=True)
            if first == 3 or (first == 2 and total == 7):
                assert hist == {0: (2 if first == 2 else 1)}
            if first == 2 and total == 6:
                assert hist == {0:1, 3:1}
