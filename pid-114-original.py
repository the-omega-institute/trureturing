from collections import Counter
from runpy import run_path
replay = run_path("separated-deficit-eight.py")
affine = run_path("marginal-interval-glue.py")["glue"]
tables, square, edge = [replay[name] for name in ["tables", "square_capacity", "edge_capacity"]]
for distance in (2, 3):
    full = (1 << distance) - 1
    banks = []
    for i in range(8):
        deficit = (full & ((1 << i) - 1)) | ((full >> (i + 1)) << i)
        banks.append(tuple(row for row in tables(7, (0,) * 35, deficit) if square(row)))
    print("distance", distance, "seven-bank sizes", [len(facet) for facet in banks], flush=True)
    doubled = Counter()
    physical = 0
    for row in affine(banks, 2):
        doubled[row.count(2)] += 1
        physical += edge(row)
    print("distance", distance, "doubled histogram", dict(doubled), "physical", physical, flush=True)
