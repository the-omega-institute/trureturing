"""Enumerate colliding-phantom seven-axis supports up to coordinate permutation."""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

quarter_marginals = run_path(str(Path(__file__).with_name("coincident-phantom-quartic.py")))
tables = quarter_marginals["tables"]
drop = quarter_marginals["drop"]
AXES = frozenset(range(7))
FACES = tuple(combinations(range(7), 4))
TRIANGLES = tuple(combinations(range(7), 3))
TRIANGLE_INDEX = {face: i for i, face in enumerate(TRIANGLES)}
PAIRS = tuple(combinations(range(7), 2))
PAIR_LINKS = tuple(tuple(i for i, face in enumerate(TRIANGLES) if set(pair) <= set(face))
                   for pair in PAIRS)
BASE_CYCLES = tuple((1 << TRIANGLE_INDEX[face]) |
                    sum(1 << TRIANGLE_INDEX[(0, *edge)] for edge in combinations(face, 2))
                    for face in combinations(range(1, 7), 3))


def support_orbits():
    # A binary 2-cycle is determined by its triangles unattached to vertex 0.
    # For each chosen base triangle add the boundary of its cone from 0.
    cycles = {0}
    for sphere in BASE_CYCLES:
        cycles |= {mask ^ sphere for mask in cycles}
    links = tuple(sum(1 << i for i in indices) for indices in PAIR_LINKS)
    admissible = {mask for mask in cycles if all((mask & link).bit_count() <= 2 for link in links)}
    print("labelled closed supports", len(admissible), flush=True)
    while admissible:
        representative = min(admissible)
        triangles = tuple(t for i, t in enumerate(TRIANGLES) if representative >> i & 1)
        orbit = set()
        for permutation in permutations(range(7)):
            orbit.add(sum(1 << TRIANGLE_INDEX[tuple(sorted(permutation[v] for v in face))]
                          for face in triangles))
        assert orbit <= admissible
        admissible.difference_update(orbit)
        yield tuple(sorted(tuple(sorted(AXES.difference(face))) for face in triangles)), len(orbit)


def signings(support, deficit=0):
    active = set(support)
    facets = [(tuple(combinations(sorted(AXES - {axis}), 4)), drop(deficit, axis))
              for axis in AXES]
    facets.sort(key=lambda facet: -len(active.intersection(facet[0])))
    (first, first_deficit), *others = facets
    on_first = tuple(f for f in first if f in active)
    off_first = tuple(f for f in support if f not in first)
    for values in product((-1, 1), repeat=len(on_first)):
        signs = dict(zip(on_first, values, strict=True))
        if not tables(6, tuple(signs.get(face, 0) for face in first), first_deficit):
            continue
        for remainder in product((-1, 1), repeat=len(off_first)):
            whole = signs | dict(zip(off_first, remainder, strict=True))
            if all(tables(6, tuple(whole.get(face, 0) for face in facet), facet_deficit)
                   for facet, facet_deficit in others):
                yield tuple(whole.get(face, 0) for face in FACES)


def accepted_orbits():
    for support, orbit_size in support_orbits():
        candidates = tuple(signings(support))
        accepted = tuple(values for values in candidates if tables(7, values))
        print("support", len(support), "orbit", orbit_size, "six-compatible", len(candidates),
              "seven-compatible", len(accepted), support if accepted else "", flush=True)
        yield support, accepted


if __name__ == "__main__":
    summary = Counter((len(support), bool(accepted)) for support, accepted in accepted_orbits())
    print("classification", dict(sorted(summary.items())), flush=True)
