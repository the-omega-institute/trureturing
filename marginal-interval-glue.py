"""Glue compatible binary-cube projections using the interval for the origin."""
from functools import cache
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name("same-class-high.py")))
joins = core["joins"]
project = core["project"]
drop = core["glue"].__globals__["drop"]


@cache
def cube_steps(dimension):
    return tuple((x, i := (x & -x).bit_length() - 1, drop(x, i),
                  x ^ (1 << i), x.bit_count() % 2)
                 for x in range(1, 1 << dimension))


def glue(facets, cap):
    dimension = len(facets)
    steps = cube_steps(dimension)
    for projections in joins(facets):
        # The projected binary defect has sum zero across every cube edge
        # because every facet satisfies its own projected binary equation.
        # Its constant value is the sum of the facet entries at the origin.
        if sum(row[0] for row in projections) % 2:
            continue
        constants = [0] * (1 << dimension)
        low, high = 0, cap
        for x, i, deleted, previous, odd in steps:
            value = projections[i][deleted] - constants[previous]
            constants[x] = value
            if odd:
                low = max(low, value - cap)
                high = min(high, value)
            else:
                low = max(low, -value)
                high = min(high, cap - value)
            if low > high:
                break
        else:
            for origin in range(low, high + 1):
                row = tuple(value + (origin if x.bit_count() % 2 == 0 else -origin)
                            for x, value in enumerate(constants))
                assert all(project(row, axis) == projection
                           for axis, projection in enumerate(projections))
                yield row
