"""Orbit replay for eight-axis margins with two to four separating coordinates."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path
import sys

eight = run_path(str(Path(__file__).with_name("coincident-eight-join.py")))
seven = eight["seven"]
tables = seven["tables"]
seven_faces = seven["FACES"]
eight_faces = eight["FACES"]
seven_index = {face: i for i, face in enumerate(seven_faces)}


def square_capacity(row):
    if row.count(3) > 42:
        return False
    for x, count in enumerate(row):
        if count not in (1, 2, 3):
            continue
        adjacent = tuple(row[x ^ (1 << axis)] for axis in range(7))
        # Two omitted directions have 84 internal edges altogether. The
        # occupied corners and the binary contacts of unoccupied corners
        # force five external contacts for counts 1 or 3 and six for 2.
        if sum(adjacent) < (6 if count == 2 else 5):
            return False
        if count == 3 and sum(max(0, occupancy - 1) for occupancy in adjacent) > 5:
            return False
    return True


def edge_capacity(row):
    if row.count(2) != 42:
        return False
    for x, count in enumerate(row):
        if count == 0:
            continue
        neighbors = tuple(row[x ^ (1 << axis)] for axis in range(8))
        if count == 2 and (neighbors.count(1) != 4 or 2 in neighbors):
            return False
        if count == 1 and (neighbors.count(2) > 3 or sum(neighbors) < 4):
            return False
    return True


def permute_faces(permutation):
    return tuple(seven_index[tuple(sorted(permutation[axis] for axis in face))]
                 for face in seven_faces)


def canonical_seeds(orbits, weight, physical):
    seeds = set()
    counts = Counter()
    for support, _ in orbits:
        for different in combinations(range(7), weight):
            deficit = sum(1 << axis for axis in different)
            order = tuple(axis for axis in range(7) if axis not in different) + different
            alignment = permute_faces(tuple(order.index(axis) for axis in range(7)))
            for values in seven["signings"](support, deficit):
                rows = tables(7, values, deficit)
                if any(square_capacity(row) for row in rows) if physical else bool(rows):
                    counts[len(support)] += 1
                    seeds.add(eight["signed_masks"](values, alignment))
    print("seven-axis projected distance", weight, "surviving signings by support size",
          dict(sorted(counts.items())), "distinct seeds", len(seeds), flush=True)
    return seeds


def labelled_bank(seeds, weight):
    first = range(7 - weight)
    second = range(7 - weight, 7)
    action = [permute_faces(p + q) for p, q in product(permutations(first), permutations(second))]
    bank = set()
    representatives = []
    embed = eight["embed"]
    for positive, negative in sorted(seeds):
        if (positive, negative) in bank:
            continue
        representatives.append((positive, negative))
        bank.update((embed(positive, relabel), embed(negative, relabel)) for relabel in action)
    print("seven-axis projected distance", weight, "stabilizer orbits", len(representatives),
          "labelled signed configurations", len(bank), flush=True)
    return representatives, bank


def join(weights, seeds, banks):
    facets = eight["FACETS"]
    known = sum(1 << i for i in facets[0])
    lookups = []
    embed = eight["embed"]
    for facet, weight in zip(facets[1:], weights[1:], strict=True):
        facet_mask = sum(1 << i for i in facet)
        overlap = known & facet_mask
        index = defaultdict(list)
        for pos, neg in banks[weight]:
            pos, neg = embed(pos, facet), embed(neg, facet)
            index[pos & overlap, neg & overlap].append((pos, neg))
        lookups.append((overlap, index))
        known |= facet_mask
    assert known == (1 << len(eight_faces)) - 1

    def search(depth, positive, negative):
        if depth == len(lookups):
            yield positive, negative
            return
        overlap, index = lookups[depth]
        for pos, neg in index.get((positive & overlap, negative & overlap), ()):
            yield from search(depth + 1, positive | pos, negative | neg)

    for positive, negative in seeds:
        yield from search(0, embed(positive, facets[0]), embed(negative, facets[0]))


def run(weight, physical):
    assert 1 <= weight <= 4
    orbits = tuple(seven["support_orbits"]())
    seeds, banks = {}, {}
    for local_weight in (weight - 1, weight):
        raw = canonical_seeds(orbits, local_weight, physical)
        seeds[local_weight], banks[local_weight] = labelled_bank(raw, local_weight)
    # Coordinate deletion preserves the ordering that puts the deficit axes last.
    weights = [weight - 1] * weight + [weight] * (8 - weight)
    deficit = ((1 << weight) - 1) << (8 - weight)
    compatible = Counter()
    extended = Counter()
    for pos, neg in join(weights, seeds[weight - 1], banks):
        support_size = (pos | neg).bit_count()
        compatible[support_size] += 1
        values = tuple(((pos >> i) & 1) - ((neg >> i) & 1) for i in range(len(eight_faces)))
        rows = tables(8, values, deficit)
        if physical:
            rows = tuple(row for row in rows if edge_capacity(row))
        if rows:
            if not extended:
                print("first valid eight-axis marginal", pos, neg, rows[0], flush=True)
            extended[support_size] += 1
    print("eight-axis assigned distance", weight, "seven-axis compatible",
          dict(sorted(compatible.items())), flush=True)
    print("eight-axis assigned distance", weight, "valid extensions",
          dict(sorted(extended.items())), flush=True)
    return compatible, extended


if __name__ == "__main__":
    run(int(sys.argv[1]), "--physical" in sys.argv)
