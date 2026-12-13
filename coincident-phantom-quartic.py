"""Exact bounded colliding-phantom marginals with prescribed quartic corrections."""
from functools import cache
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

glue = run_path(str(Path(__file__).with_name("same-class-high.py")))["glue"]
drop = glue.__globals__["drop"]


@cache
def tables(dimension, coefficients, deficit=0):
    if dimension == 4:
        a, = coefficients
        return (tuple(16 - 2 * ((x == 0) + (x == deficit)) + (-1) ** x.bit_count() * a
                      for x in range(16)),)
    mapping = dict(zip(combinations(range(dimension), 4), coefficients, strict=True))
    facets = [
        tables(dimension - 1, tuple(mapping[face] for face in combinations(
            tuple(j for j in range(dimension) if j != axis), 4
        )), drop(deficit, axis))
        for axis in range(dimension)
    ]
    cap = {5: 9, 6: 5, 7: 3, 8: 2}[dimension]
    return tuple(sorted(set(glue(dimension, facets, cap))))


def star_faces(dimension):
    cores = ({0, 1, 2}, {3, 4, 5})
    return tuple(face for face in combinations(range(dimension), 4)
                 if any(core.issubset(face) for core in cores))


if __name__ == "__main__":
    surviving = [dict()]
    for dimension in (6, 7, 8):
        all_faces = tuple(combinations(range(dimension), 4))
        parent_faces = set(star_faces(dimension - 1)) if dimension > 6 else set()
        new_faces = tuple(face for face in star_faces(dimension) if face not in parent_faces)
        extensions = []
        table_count = 0
        for previous in surviving:
            for signs in product((-1, 1), repeat=len(new_faces)):
                labels = previous | dict(zip(new_faces, signs, strict=True))
                rows = tables(dimension, tuple(labels.get(face, 0) for face in all_faces))
                if rows:
                    extensions.append(labels)
                    table_count += len(rows)
        surviving = extensions
        print(dimension, "axes:", len(surviving), "signings;", table_count, "tables", flush=True)
