"""Join the allowed signed seven-axis configurations on eight agreement axes."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

seven = run_path(str(Path(__file__).with_name("coincident-seven-orbits.py")))
SEVEN = seven["FACES"]
AXES = frozenset(range(8))
FACES = tuple(combinations(range(8), 4))
FACE_INDEX = {face: i for i, face in enumerate(FACES)}
FACETS = tuple(tuple(FACE_INDEX[face] for face in combinations(sorted(AXES - {axis}), 4))
               for axis in reversed(range(8)))


def signed_masks(values, positions):
    return (sum(1 << i for i, value in zip(positions, values, strict=True) if value == 1),
            sum(1 << i for i, value in zip(positions, values, strict=True) if value == -1))


def labelled_bank(seeds):
    nonzero = [tuple((i, v) for i, v in enumerate(row) if v) for row in seeds]
    bank = set()
    index = {face: i for i, face in enumerate(SEVEN)}
    for permutation in permutations(range(7)):
        labels = tuple(1 << index[tuple(sorted(permutation[v] for v in face))] for face in SEVEN)
        for signed in nonzero:
            bank.add((sum(labels[i] for i, value in signed if value == 1),
                      sum(labels[i] for i, value in signed if value == -1)))
    return bank


def embed(mask, positions):
    value = 0
    while mask:
        bit = mask & -mask
        value |= 1 << positions[bit.bit_length() - 1]
        mask ^= bit
    return value


def join(seeds, bank):
    known = sum(1 << i for i in FACETS[0])
    lookups = []
    for facet in FACETS[1:]:
        facet_mask = sum(1 << i for i in facet)
        overlap = known & facet_mask
        index = defaultdict(list)
        for pos, neg in bank:
            pos, neg = embed(pos, facet), embed(neg, facet)
            index[pos & overlap, neg & overlap].append((pos, neg))
        lookups.append((overlap, index))
        known |= facet_mask
    assert known == (1 << len(FACES)) - 1

    def search(depth, pos, neg):
        if depth == len(lookups):
            yield pos, neg
            return
        overlap, index = lookups[depth]
        for new_pos, new_neg in index.get((pos & overlap, neg & overlap), ()):
            yield from search(depth + 1, pos | new_pos, neg | new_neg)

    # A permutation of the first seven axes fixes axis 7 and can move
    # the first facet's support back to the representative used in seeds.
    for row in seeds:
        yield from search(0, *signed_masks(row, FACETS[0]))


if __name__ == "__main__":
    seeds = tuple(row for _, rows in seven["accepted_orbits"]() for row in rows)
    bank = labelled_bank(seeds)
    print("seven-axis signed representatives by unsigned support", len(seeds), flush=True)
    print("labelled seven-axis signed configurations", len(bank), flush=True)
    passed_seven = Counter()
    passed_eight = Counter()
    for pos, neg in join(seeds, bank):
        values = tuple(((pos >> i) & 1) - ((neg >> i) & 1) for i in range(len(FACES)))
        weight = (pos | neg).bit_count()
        passed_seven[weight] += 1
        if seven["tables"](8, values):
            passed_eight[weight] += 1
            print("eight-axis survivor", weight, pos, neg, flush=True)
    print("global signings compatible with all seven-axis facets", dict(sorted(passed_seven.items())))
    print("global signings supporting an eight-axis marginal", dict(sorted(passed_eight.items())))
    assert len(seeds) == 53 and len(bank) == 23940
    assert passed_seven == {16: 77, 20: 18, 24: 12, 28: 14}
    assert not passed_eight
