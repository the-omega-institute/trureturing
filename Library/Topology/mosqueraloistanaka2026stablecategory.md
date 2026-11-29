---
bibkey: mosqueraloistanaka2026stablecategory
authors: David Mosquera-Lois and Kohei Tanaka
year: 2026
title: Weak, stable, and ordinary Lusternik-Schnirelmann category of finite spaces
doi: 10.48550/arXiv.2609.39615
url: https://arxiv.org/abs/2609.39615v1
claim: Question 6.3 asks whether the stable category of every finite T₀-space is at most twice its weak category.
strata_touched:
  - D5/S3/Topology/StableCategory/CentroidOmission
  - D5/S3/Topology/StableCategory/RootConeColour
  - D5/S3/Topology/StableCategory/CycleBasisVertexSplit
  - D5/S3/Topology/RelativeConeRigidity
  - D5/S3/Topology/MatchedFaceIncidenceForest
  - D5/S3/Topology/DescendingClosureContiguity
  - D5/S3/Topology/SubdivisionCategoricalCover
  - D5/S3/Topology/SmallPosetSubdivisionCategory
  - D5/S3/Topology/FiniteCategoricalCoverCertificate
  - D5/S3/Topology/SmallAcyclicCategoricalCovers
  - D5/S3/Topology/ThirteenPointStructuralCategoricalCovers
  - D5/S3/Topology/SmallSubdivisionCategoricalCovers
  - D5/S3/Topology/CrossedExtremalProfiles
  - D5/S3/Topology/RelativeDerivedContiguity
  - D5/S3/Topology/BarycentricGraphDistance
  - D5/S3/Topology/BarycentricNeighborhoodIteration
  - D5/S3/Topology/BarycentricBaseRigidity
  - D5/S3/Topology/ConnectedCategoryGraft
  - D5/S3/Topology/PathContiguity
  - D5/S3/Topology/FixedTargetGraphTermination
  - D5/S3/Topology/GraphSubdivisionIntervals
  - D5/S3/Topology/GraphSubdivisionHalves
  - D5/S3/Topology/GraphSubdivisionNullhomotopy
  - D5/S3/Topology/GraphSubdivisionPositions
  - D5/S3/Topology/GeometricGraphTermination
  - D5/S3/Topology/RankedCofaceContiguity
  - D5/S3/Topology/CofaceComparisonObstruction
  - D5/S3/Topology/CofaceTriangleCollapse
  - D5/S3/Topology/RetractionCoordinate
  - D5/S3/Topology/StableCategory/TetrahedralGraphIteration
  - D5/S3/Topology/StableCategory/TetrahedralCategoricalCover
  - D5/S3/Topology/BarycentricRealization
  - D5/S3/Topology/StableCategory/FourPieceCategoricalCover
  - D5/S3/Topology/StableCategory/DimensionFourCategoricalColour
  - D5/S3/Topology/StableCategory/LebesgueStarAssignment
  - D5/S3/Topology/StableCategory/TetrahedralOneSidedRefinement
  - D5/S3/Topology/StableCategory/TetrahedralAsymmetricIteration
  - D5/S3/Topology/StableCategory/ThreePieceCategoricalCover
  - D5/S3/Topology/StableCategory/DepthZeroElementaryExpansion
  - D5/S3/Topology/StableCategory/ExactCategoricalExtension
  - D5/S3/Topology/StableCategory/MixedSimplexChart
  - D5/S3/Topology/StableCategory/MixedSimplexAttachment
  - D5/S3/Topology/StableCategory/ShellingExactExtension
  - D5/S3/Topology/StableCategory/ProductRigidCores
  - D5/S3/Topology/StableCategory/ProductStableCover
  - D5/S3/Topology/StableCategory/ProductStableLower
  - D5/S3/Topology/StableCategory/DisjointCoverObstruction
  - D5/S3/Topology/StableCategory/HalesJewettCategoricalCover
  - D5/S3/Topology/StableCategory/SevenTrianglePowerCovers
  - D5/S3/Topology/StableCategory/UnrestrictedFactorPowers
  - D5/S3/Topology/StableCategory/ShellingColourCriterion
  - D5/S3/Topology/StableCategory/ShellingColourObstruction
  - D5/S3/Topology/StableCategory/CategoricalCoverFactorization
  - D5/S3/Topology/SimplicialNullhomotopyApproximation
  - D5/S3/Topology/StableCategory/OrderComplexNullhomotopy
  - D5/S3/Geometry/Gluing/RelativeDeformationRetract
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Topology/mosqueraloistanaka2026stablecategory -->

# Weak and stable category of finite spaces

Question 6.3 asks whether `cat_s(X) ≤ 2 cat_w(X)`.
The stable invariant takes the minimum of the ordinary finite-space category
over all barycentric subdivisions. The weak invariant is the category of
the realization of the order complex. The paper uses unreduced category.

## Locator

Section 2 and Question 6.3 of the cited preprint give the category invariants
and the proposed inequality. Proposition 5.2 and Question 6.2 give the
height-one family and the connected realization problem. DOI
10.48550/arXiv.2609.39615.
[Preprint v1](https://arxiv.org/abs/2609.39615v1)

## Connected realizations

For a connected finite poset `X`, identify a minimal point with one of the
minima of the height-one poset `B_m` with `m ≥ 2` common maxima. The graft has
ordinary category `max(cat(X), m)`. The Lean theorem gives the exact criterion
for a categorical lower cover of each size. The principal lower sets of `B_m`
contract to the shared point while fixing it. In the lower bound, a piece
containing two maxima would contract the four-point retract whose identity is
isolated among pointwise-comparable maps.

Subdivision preserves this union and its minimal shared point. At positive
depth the subdivided `B_m` has a lower cover by the face posets of two
subdivided tree stars. Leaf pruning gives the rooted contraction required at
the common point. The same cover argument at positive depths yields stable
category `max(cat_s(X), 2)`. The classical wedge formula gives weak category
`max(cat_w(X), 2)`.

For `a ≥ 2`, take the opposite face poset of the first barycentric subdivision
of a triangulated `(a − 1)`-torus. For each face dimension, the open set of
faces meeting that dimension color contracts through the projection onto its
discrete color class. The torus cup-length gives weak category `a`, so all
three categories equal `a`. Grafting `B_c` yields every connected triple
`(a, a, c)` with `2 ≤ a ≤ c`. The Lean module proves the ordinary cover formula
used in this construction. The stable and weak formulas and the torus argument
are mathematical deductions using the subdivision and classical category
comparisons.

## A coface bound on a collapse sequence

If each lower face paired with a triangle has at most two original
triangular cofaces, a collapse sequence removing all triangles has
an edge–triangle incidence forest on its deleted faces. The analogous
proof works in any fixed pair of consecutive dimensions. The Lean theorem
extracts an indexed matching from an actual elementary collapse sequence.
An additional coface must precede the assigned one. A cycle would have
a greatest rank with two distinct predecessors.

For a two-dimensional collapse onto a tree, color the vertices of the
first barycentric subdivision according to whether the face survives
the triangle removals. The induced complexes are the subdivided tree
and the incidence forest. The corresponding neighborhoods in the
second barycentric subdivision retract by intersecting each face with
the selected vertices. Each forest component contracts in the connected
ambient complex, giving a two-piece categorical cover. The Lean
incidence result addresses the forest step.
[Subdivision and contiguity](https://arxiv.org/abs/1605.01322v2)

## Conjecture 6.1 and categorical covers

Conjecture 6.1 asks for the least size of a finite space with both category
inequalities strict. Corollary 4.2 attains twelve points. The Lean theorem
`SubdivisionCategoricalCover.hasCategoricalCover_double_subdivision`
supplies the subdivision step for the lower bound. Two categorical induced
subposets covering a finite poset give two categorical open subsets of its
second subdivision. In the first subdivision each chain meeting a chosen
set contracts through its intersection with that set. In the second
subdivision the smallest chain in each flag makes the two lower sets cover.

The computer-assisted lower bound is twelve. For a connected core of at
most eleven points, simultaneous strictness with weak category at least two
requires at least four maximal points. The corresponding Lean theorem
partitions such a core into two categorical subsets and bounds the category
of its second subdivision by two. It uses the two extrema above and below
each intermediate point in a core and the limit of four intermediate points
when there are at least three minima.

With weak category one, the nine-point theorem of Cianci and Ottina reduces
the remaining range to sizes nine through eleven. A core with at most two
maxima already has a two-cover by principal lower sets. For the rest, take
the McKay catalogue of Hasse diagrams on eight, nine and ten points and
extend each poset at one maximum. Use a lower ideal with no greatest
element, exclude all old maxima, and for each old up beat point include that
point and exclude its former least strict upper neighbor. Discard orders
with a down beat point, and use connectedness and vanishing reduced
homology over the field of two elements. The latter conditions hold for
every weakly contractible candidate. This yields 2, 10 and 93 isomorphism
classes with at least three maxima. The Lean kernel checks two explicit
lower sets and their inclusion-to-constant zigzags for every listed class.
The exhaustive enumeration uses the published catalogue and integer
computation.

Passing to cores preserves the three categories, which are additive over
components. Any component with a strict weak-to-stable inequality needs at
least nine points. For weak category one this uses Cianci and Ottina. For
weak category at least two, a core on at most eight points has a stable
two-cover by the same intermediate-point argument. Under the size bound
of eleven the other components therefore contribute equally to all three
categories.
[Conjecture 6.1 and Corollary 4.2](https://arxiv.org/html/2609.39615v1#S6)
[McKay catalogue](https://users.cecs.anu.edu.au/~bdm/data/digraphs.html)

## The extremal twelve-point spaces

The minimum in Conjecture 6.1 is attained by exactly two isomorphism
classes, the examples in Corollary 4.2 and Example 4.3. For weak
category one an exhaustive comparison of the 782 twelve-point
acyclic cores with at least three maxima leaves two orders with
ordinary category greater than two. Removing their three maxima
recovers the two nine-point cores in the paper. Both have a
categorical vertex partition and thus a two-cover after subdivision.

For weak category at least two, a strict example requires at least
four maxima. The intermediate-point count reduces the new cases
to five intermediate points between three minima and four maxima,
or four intermediate points between four minima and four maxima.
In the first case ten incidences with the maxima force a triple
sharing an upper bound, and its complementary pair shares a lower
bound. In the second case a common bound for three points suffices.
Otherwise the minimum and maximum incidences both have degree two.
The only obstruction to dividing the intermediate points into
oppositely bounded pairs is the doubled matching and complementary
four-cycle. The corresponding order and its dual admit the
categorical partition checked in Lean.

These proofs also rule out a counterexample to Question 6.3 on
at most twelve points. The weak-category-one case uses the acyclic
census. For weak category at least two, up to four maxima give
ordinary category at most four. With five or more maxima, a core on
at most twelve points has at most seven nonmaximal points, and the
structural bound gives stable category at most two.
[Conjecture 6.1 and Question 6.3](https://arxiv.org/html/2609.39615v1#S6)

The census program generates lower-mask tables directly from the
extrema profiles and exact binary homology. Its default mode covers
four through eleven points. Use `--twelve` for twelve points and
pass the resulting tables to the checker with Python 3.10 or later. The checker
enumerates categorical covers in the ambient poset and records the
two categorical vertex partitions at size twelve.
### Replaying the census

Save the C and Python blocks below as `census.c` and `covers.py`. Use
a C11 compiler and Python 3.10 or later.

```sh
cc -std=c11 -O3 census.c -o census
./census --twelve > orders.txt
python3 covers.py --classify-twelve orders.txt partitions.json
```

<details>
<summary>C enumeration</summary>

```c
/*
 * Catalogue-free census for the finite-space category bounds.
 * Compile with cc -std=c11 -O3. With no argument, replay sizes four through
 * eleven. With --twelve, replay size twelve. Output is one lower-mask table
 * per labelled acyclic presentation.
 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

enum { MAX_VERTICES = 12, MASKS = 1 << MAX_VERTICES, UNKNOWN_EULER = -1000 };

typedef unsigned Order[MAX_VERTICES];

static unsigned bit(int point) { return 1U << point; }
static int first(unsigned nonzero) { return __builtin_ctz(nonzero); }
static int size(unsigned mask) { return __builtin_popcount(mask); }

static void transpose(const Order lower, Order upper, int vertices) {
    memset(upper, 0, sizeof(Order));
    for (int x = 0; x < vertices; ++x)
        for (unsigned rest = lower[x]; rest; rest &= rest - 1)
            upper[first(rest)] |= bit(x);
}

static int euler(const Order lower, unsigned subset, int memo[MASKS]) {
    if (memo[subset] != UNKNOWN_EULER) return memo[subset];
    int minimal = first(subset);
    for (unsigned rest = subset; rest; rest &= rest - 1) {
        minimal = first(rest);
        if ((lower[minimal] & subset) == bit(minimal)) break;
    }
    unsigned other = subset ^ bit(minimal);
    unsigned link = 0;
    for (unsigned rest = other; rest; rest &= rest - 1)
        if (lower[first(rest)] & bit(minimal)) link |= bit(first(rest));
    return memo[subset] = euler(lower, other, memo) + 1 - euler(lower, link, memo);
}

typedef struct {
    int count[MAX_VERTICES + 2];
    unsigned by_size[MAX_VERTICES + 2][MASKS];
} Chains;

static void chains(const Order upper, Chains *faces, unsigned chain, unsigned choices) {
    for (unsigned rest = choices; rest; rest &= rest - 1) {
        int x = first(rest);
        unsigned larger = chain | bit(x);
        int rank = size(larger);
        faces->by_size[rank][faces->count[rank]++] = larger;
        chains(upper, faces, larger, choices & upper[x] & ~bit(x));
    }
}

static int boundary_rank(const Chains *faces, int rank) {
    int rows = faces->count[rank - 1];
    int blocks = (rows + 63) / 64;
    int index[MASKS];
    uint64_t pivots[rows][blocks];
    memset(pivots, 0, sizeof(pivots));
    for (int i = 0; i < rows; ++i) index[faces->by_size[rank - 1][i]] = i;
    int result = 0;
    for (int j = 0; j < faces->count[rank]; ++j) {
        uint64_t vector[blocks];
        memset(vector, 0, sizeof(vector));
        unsigned simplex = faces->by_size[rank][j];
        for (unsigned rest = simplex; rest; rest &= rest - 1) {
            int row = index[simplex ^ bit(first(rest))];
            vector[row / 64] |= UINT64_C(1) << (row % 64);
        }
        for (int block = blocks - 1; block >= 0; --block) {
            while (vector[block]) {
                int pivot = 63 - __builtin_clzll(vector[block]);
                int row = 64 * block + pivot;
                if (pivots[row][block] == 0) {
                    memcpy(pivots[row], vector, sizeof(vector));
                    ++result;
                    block = 0;
                    break;
                }
                for (int k = 0; k <= block; ++k) vector[k] ^= pivots[row][k];
            }
        }
    }
    return result;
}

static int acyclic(const Order upper, int vertices) {
    Chains faces;
    memset(faces.count, 0, sizeof(faces.count));
    chains(upper, &faces, 0, bit(vertices) - 1);
    int previous = 0;
    for (int rank = 2; faces.count[rank - 1]; ++rank) {
        int boundary = boundary_rank(&faces, rank);
        int betti = faces.count[rank - 1] - previous - boundary;
        if (betti != (rank == 2 ? 1 : 0)) return 0;
        previous = boundary;
    }
    return 1;
}

static int has_beat_point(const Order bounds, int vertices) {
    for (int x = 0; x < vertices; ++x) {
        unsigned strict = bounds[x] ^ bit(x);
        for (unsigned rest = strict; rest; rest &= rest - 1)
            if ((bounds[first(rest)] & strict) == strict) return 1;
    }
    return 0;
}

typedef struct { unsigned minima, maxima; } Profile;
typedef struct { int minimum, maximum; } Edge;

typedef struct {
    int n, minima, maxima, top_begin;
    unsigned low_mask, middle_mask;
    int profile_count;
    Profile profile[MASKS];
    Order lower, above;
    uint64_t euler_matches, acyclic_matches;
} Census;

static void check(Census *c) {
    if (has_beat_point(c->lower, c->n)) return;
    Order upper;
    transpose(c->lower, upper, c->n);
    if (has_beat_point(upper, c->n)) return;
    for (int a = 0; a < c->minima; ++a)
        if (upper[a] == bit(a)) return;
    for (int b = c->top_begin; b < c->n; ++b)
        if (c->lower[b] == bit(b)) return;
    ++c->euler_matches;
    if (!acyclic(upper, c->n)) return;
    ++c->acyclic_matches;
    for (int x = 0; x < c->n; ++x)
        printf("%u%c", c->lower[x], x + 1 == c->n ? '\n' : ' ');
}

static void choose_edges(Census *c, const Edge *edges, int edge_count, int start, int need) {
    if (need == 0) {
        check(c);
        return;
    }
    for (int i = start; i <= edge_count - need; ++i) {
        Edge e = edges[i];
        c->lower[e.maximum] |= bit(e.minimum);
        choose_edges(c, edges, edge_count, i + 1, need - 1);
        c->lower[e.maximum] ^= bit(e.minimum);
    }
}

static void finish(Census *c) {
    Edge edges[MAX_VERTICES * MAX_VERTICES];
    int edge_count = 0;
    for (int b = c->top_begin; b < c->n; ++b) {
        c->lower[b] = bit(b);
        for (int x = c->minima; x < c->top_begin; ++x)
            if (c->above[x] & bit(b - c->top_begin)) c->lower[b] |= c->lower[x];
        for (int a = 0; a < c->minima; ++a)
            if (!(c->lower[b] & bit(a))) edges[edge_count++] = (Edge){a, b};
    }
    int memo[MASKS];
    unsigned full = bit(c->n) - 1;
    for (unsigned i = 1; i <= full; ++i) memo[i] = UNKNOWN_EULER;
    memo[0] = 0;
    /* An unforced extremal relation adds exactly one edge and no triangles. */
    int missing_edges = euler(c->lower, full, memo) - 1;
    if (missing_edges >= 0 && missing_edges <= edge_count)
        choose_edges(c, edges, edge_count, 0, missing_edges);
}

static void assign(Census *c, int x, int next_profile) {
    if (x == c->top_begin) {
        finish(c);
        return;
    }
    for (int i = next_profile; i < c->profile_count; ++i) {
        Profile p = c->profile[i];
        c->above[x] = p.maxima;
        unsigned eligible = 0;
        for (int y = c->minima; y < x; ++y) {
            unsigned lower_profile = c->lower[y] & c->low_mask;
            if ((lower_profile & p.minima) == lower_profile && (p.maxima & c->above[y]) == p.maxima)
                eligible |= bit(y);
        }
        for (unsigned subset = eligible;; subset = (subset - 1) & eligible) {
            unsigned ideal_closure = subset;
            for (unsigned rest = subset; rest; rest &= rest - 1)
                ideal_closure |= c->lower[first(rest)] & c->middle_mask;
            if (ideal_closure == subset) {
                c->lower[x] = bit(x) | p.minima | subset;
                assign(c, x + 1, i);
            }
            if (!subset) break;
        }
    }
}

static void prepare(Census *c, int vertices, int minima, int maxima) {
    c->n = vertices;
    c->minima = minima;
    c->maxima = maxima;
    c->top_begin = vertices - maxima;
    c->low_mask = bit(minima) - 1;
    c->middle_mask = (bit(c->top_begin) - 1) ^ c->low_mask;
    c->profile_count = 0;
    c->euler_matches = c->acyclic_matches = 0;
    for (int x = 0; x < minima; ++x) c->lower[x] = bit(x);
    for (unsigned low = 1; low < bit(minima); ++low)
        for (unsigned high = bit(maxima) - 1; high; --high)
            if (size(low) >= 2 && size(high) >= 2)
                c->profile[c->profile_count++] = (Profile){low, high};
}

int main(int argc, char **argv) {
    int twelve = argc == 2 && strcmp(argv[1], "--twelve") == 0;
    if (argc != 1 && !twelve) {
        fprintf(stderr, "Usage: %s [--twelve]\n", argv[0]);
        return 2;
    }
    uint64_t euler_matches = 0, acyclic_matches = 0;
    for (int n = twelve ? 12 : 4; n <= (twelve ? 12 : 11); ++n) {
        int first_maxima = n < 9 ? 2 : 3;
        for (int a = 2; a + first_maxima <= n; ++a) {
            for (int b = first_maxima; a + b <= n; ++b) {
                Census census;
                prepare(&census, n, a, b);
                assign(&census, a, 0);
                euler_matches += census.euler_matches;
                acyclic_matches += census.acyclic_matches;
            }
        }
    }
    fprintf(stderr, "Euler matches: %llu, acyclic presentations: %llu\n",
            (unsigned long long)euler_matches, (unsigned long long)acyclic_matches);
    return 0;
}
```

</details>

<details>
<summary>Python cover checker</summary>

```python
"""Find and check two categorical lower sets covering each census candidate."""

from collections import Counter, defaultdict, deque
from itertools import permutations, product
import json
from pathlib import Path
import sys


def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def upward(lower):
    return tuple(sum(1 << j for j, column in enumerate(lower) if column >> i & 1)
                 for i in range(len(lower)))


def canonical(lower):
    upper = upward(lower)
    classes = defaultdict(list)
    for x, (below, above) in enumerate(zip(lower, upper)):
        classes[below.bit_count(), above.bit_count()].append(x)
    blocks = [permutations(group) for _, group in sorted(classes.items())]
    best = None
    for ordered_blocks in product(*blocks):
        labels = [x for block in ordered_blocks for x in block]
        encoded = tuple(sum(1 << j for j, y in enumerate(labels) if lower[x] >> y & 1)
                        for x in labels)
        if best is None or encoded < best:
            best = encoded
    return best


def contract(lower, upper, domain):
    vertices = tuple(points(domain))
    active = domain
    image = vertices
    prefix = [image]

    while active.bit_count() > 1:
        deletion = None
        for x in points(active):
            rest = active ^ (1 << x)
            below = lower[x] & rest
            above = upper[x] & rest
            targets = [y for y in points(below) if lower[y] & below == below]
            targets += [y for y in points(above) if upper[y] & above == above]
            if targets:
                deletion = x, targets[0]
                break
        if deletion is None:
            break
        x, y = deletion
        image = tuple(y if v == x else v for v in image)
        prefix.append(image)
        active ^= 1 << x

    core = tuple(points(active))
    if len(core) == 1:
        return prefix
    predecessor = [[j for j, y in enumerate(core) if x != y and lower[x] >> y & 1]
                   for x in core]
    successor = [[j for j, y in enumerate(core) if x != y and upper[x] >> y & 1]
                 for x in core]
    comparable = tuple(lo | hi for lo, hi in zip(lower, upper))
    previous = {core: None}
    queue = deque([core])
    while queue:
        state = queue.popleft()
        if len(set(state)) == 1:
            tail = []
            while state != core:
                tail.append(state)
                state = previous[state]
            index = {x: i for i, x in enumerate(core)}
            prefix += [tuple(step[index[x]] for x in image) for step in reversed(tail)]
            return prefix
        for i, x in enumerate(state):
            choices = comparable[x] ^ (1 << x)
            for j in predecessor[i]:
                choices &= upper[state[j]]
            for j in successor[i]:
                choices &= lower[state[j]]
            for y in points(choices):
                step = state[:i] + (y,) + state[i+1:]
                if step not in previous:
                    previous[step] = state
                    queue.append(step)
    return None


def check_cover(lower, pieces):
    full = (1 << len(lower)) - 1
    assert len(pieces) == 2 and pieces[0][0] | pieces[1][0] == full
    for domain, fence in pieces:
        vertices = tuple(points(domain))
        assert domain and all(lower[x] & domain == lower[x] for x in vertices)
        assert fence[0] == vertices and len(set(fence[-1])) == 1
        for step in fence:
            assert len(step) == len(vertices)
            assert all(0 <= im < len(lower) for im in step)
            for i, x in enumerate(vertices):
                for j, y in enumerate(vertices):
                    assert not (lower[y] >> x & 1) or lower[step[j]] >> step[i] & 1
        for f, g in zip(fence, fence[1:]):
            assert (all(lower[y] >> x & 1 for x, y in zip(f, g))
                    or all(lower[x] >> y & 1 for x, y in zip(f, g)))


def find_cover(lower):
    upper = upward(lower)
    maxima = [x for x, above in enumerate(upper) if above == 1 << x]
    for selected in range(1, (1 << len(maxima)) - 1, 2):
        domains = [0, 0]
        for i, x in enumerate(maxima):
            domains[selected >> i & 1] |= lower[x]
        pieces = []
        for domain in domains:
            fence = contract(lower, upper, domain)
            if fence is None:
                break
            pieces.append((domain, fence))
        if len(pieces) == 2:
            check_cover(lower, pieces)
            return pieces
    raise ValueError(f"No two-cover found for {lower}")


def stable_partition(lower):
    upper = upward(lower)
    full = (1 << len(lower)) - 1
    minima = sum(1 << x for x in points(full) if lower[x] == 1 << x)
    maxima = sum(1 << x for x in points(full) if upper[x] == 1 << x)
    middle = full ^ minima ^ maxima
    left_middle = middle
    while True:
        left = minima | left_middle
        right = maxima | (middle ^ left_middle)
        left_fence = contract(lower, upper, left)
        if left_fence is not None:
            right_fence = contract(lower, upper, right)
            if right_fence is not None:
                return [(left, left_fence), (right, right_fence)]
        if left_middle == 0:
            break
        left_middle = (left_middle - 1) & middle
    raise ValueError(f"No extrema partition found for {lower}")


def classify_twelve(input_path, output_path):
    labelled = {tuple(map(int, row.split())) for row in Path(input_path).read_text().splitlines()}
    assert labelled and all(len(order) == 12 for order in labelled)
    orders = {canonical(order) for order in labelled}
    exceptional = []
    for lower in sorted(orders):
        try:
            find_cover(lower)
        except ValueError:
            exceptional.append({"lower": lower, "parts": stable_partition(lower)})
    result = {
        "isomorphism_classes": len(orders),
        "with_ordinary_two_cover": len(orders) - len(exceptional),
        "stable_partitions": exceptional,
    }
    Path(output_path).write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print("Twelve vertices:", len(orders), "classes,", len(exceptional),
          "require a stable partition.")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "--classify-twelve":
        classify_twelve(sys.argv[2], sys.argv[3])
    elif len(sys.argv) == 3 and sys.argv[1] == "--check":
        records = json.loads(Path(sys.argv[2]).read_text())
        for row in records:
            pieces = [(domain, [tuple(step) for step in fence]) for domain, fence in row["pieces"]]
            check_cover(row["lower"], pieces)
        print("Validated", len(records), "two-cover certificates")
    else:
        orders = {canonical(tuple(map(int, line.split()))) for line in Path(sys.argv[1]).read_text().splitlines()}
        certificates = [{"lower": lower, "pieces": find_cover(lower)}
                        for lower in sorted(orders, key=lambda order: (len(order), order))]
        print("Two-cover certificates by size:", dict(sorted(Counter(map(len, orders)).items())))
        Path(sys.argv[2]).write_text(json.dumps(certificates, separators=(",", ":")) + "\n")
```

</details>

## Contiguity under subdivision

`DescendingClosureContiguity` proves finite ranked interpolation of
pointwise ordered order maps, relative to all vertices on which they agree.
For face posets, intersection with a selected vertex set gives the
descending map on its meeting-face neighborhood. The module proves the
relative contiguity chain for this map, the cover of flags by two such
neighborhoods, and preservation of contiguity classes by the induced
face-image maps.

`RelativeDerivedContiguity` constructs a complex whose simplices consist
of old base vertices and a flag of outside faces containing those old
vertices. For a finite source vertex type, full bases, and a contiguous
pair of vertex maps preserving and reflecting base membership, it proves
that the induced maps are joined by a simplicial contiguity chain on the
relative derived complexes. The common union of outside-face images
allows the exterior maps to be interpolated while the old map is fixed,
and permits one contiguous change of the old base map between those
interpolations. The retained base is full and every step respects the
base and exterior vertex sets, so the construction can be iterated.

`BarycentricGraphDistance` proves exact doubling of the extended
one-skeleton distance between two subcomplexes under ordinary
barycentric subdivision. The proof contracts alternating face walks
by choosing a vertex at each inclusion minimum. It also shows that
a full subcomplex containing a graph neighborhood of radius `D`
contains the corresponding neighborhood of radius `2D` after subdivision.
`BarycentricNeighborhoodIteration` constructs the order complex
in the same simplicial representation and proves the neighborhood
bound at every depth.

`BarycentricBaseRigidity` uses two applications of the neighborhood
bound to rule out a first move in a same-depth contiguity chain. If
the only vertex that can be adjoined to every incident maximal base
face is the original base vertex itself, that vertex remains fixed
throughout the chain. For relative cones each maximal base face has
its own exterior tip. Applied to a nontrivial strong core, this
obstructs a categorical piece containing the whole subdivided base.

This distance calculation supports a quantitative obstruction to
a uniform subdivision depth. Relative subdivisions of cones over a
twice subdivided triangulated torus can have arbitrarily long
prescribed initial stretches of constant category, with that
category equal to one more than the torus dimension. The Lean
modules verify the subdivision and distance ingredients. The cone
construction is a separate mathematical proof, and Question 6.3 on
the eventual stable category remains open.

## Rigidity for relative cones

After any positive number of derived subdivisions fixing the base of a
cone, every retained maximal base face has one strict coface and a
distinct exterior tip. A further relative step sends each unique coface
to the new tip indexed by that coface, so this incidence persists.

Suppose the maximal faces through each original base vertex intersect
in that vertex and at least two such faces meet there. The distinct tips
exclude exterior vertices from the intersection of their coface
neighborhoods. The maximal-face criterion then fixes every original base
vertex through all same-depth contiguity chains of the base inclusion.
The Lean theorem holds at every subsequent ordinary subdivision depth.
Question 6.3 also requires deciding the existence of a categorical
two-cover, whose members may meet only parts of the base.

## The factor-two bound for two-dimensional complexes

The stable category is at most twice the weak category when the order
complex has dimension at most two. More generally, if the inclusion
of a finite subcomplex $A$ of dimension at most two is nullhomotopic
in the realization of a finite complex $K$, after some common
ordinary subdivision depth the base is covered by two subcomplexes
categorical in the subdivided ambient complex.

In each triangle of $A$ take the tripod joining the original vertices
to its center. Together with all original vertices, these tripods
form a graph in the first subdivision. Its inclusion in the ambient
complex is nullhomotopic. One further subdivision makes the graph
full. Every nonisolated edge in this graph lies in a small triangle
in its original triangle. The small triangles chosen for different
edges are distinct, since a triangle containing two graph edges would
contradict fullness.

With the target triangulation fixed, simplicial approximation of a
nullhomotopy gives a contiguity chain from an iterated endpoint
selection on a finer subdivision of the graph to a constant. Write
$b$ for this additional source depth. In each of the chosen small
triangles replace the graph edge by a simple path joining its old
endpoints and disjoint from the triangle boundary elsewhere. At
ordinary depth $s$ the replacement can have at least $2^{b+s}$
edges. To see this, choose two disjoint interior subdivided triangles
at a fixed depth $k$, at graph distance $d>0$. Draw a simple arc in
the triangle with at least $N$ passages between these two triangles,
where $Nd\geq 2^{b+k}$. Use a sufficiently thin neighborhood and
follow the arc by a walk along fine triangle barycenters and the
barycenters of their common edges. Extend the arc parameter to the
ambient triangle. Choose disjoint closed parameter intervals that
force visits to the specified interiors. At fine depth each edge
changes the parameter by less than an interval width, so erasing
loops preserves the visits. Distance doubling shows that each
passage takes at least $2^{s-k}d$ edges. Finiteness lets the paths be
chosen at one common depth.

The replacement paths meet at the old graph vertices and preserve the
tripod incidence. Folding a chosen triangle onto its old graph edge
gives a contiguity to the identity relative to that edge. After
subdivision and restriction, the folded path maps into the subdivided
old edge. It has the same endpoints as the composite of a monotone
surjection onto the $(b+s)$-fold subdivided edge and the subdivided
endpoint selection. The two maps are contiguous through a chain
relative to their endpoints. The Lean theorem proves this interval
interpolation for finite source complexes. A maximal label among
vertices still above the pointwise minimum can be lowered one step
without violating contiguity on incident simplices. The sum of labels
strictly decreases. The relative chains glue across the graph and
then follow the subdivided nullhomotopy. Thus the replaced graph is
categorical at the same depth as its ambient target.

The complement of each tripod has three sectors, one adjacent to
each open original side. The sectors incident to one side can meet
across that side. At a different side or original vertex the
components remain separate. Consequently each complementary
component lies in the closed star of an original edge. This works
also at a free edge, an edge incident to more than two triangles,
or a maximal edge. One further subdivision makes the categorical
graph full. The induced complex on the remaining vertices lies
componentwise in subdivided closed edge stars. These stars are cones
before subdivision and their contractions persist under subdivision.
Move the resulting constant values along ambient edge paths.

Finally, a cover of the vertex set by categorical induced complexes
gives a categorical cover of the next subdivision. For a vertex
part $S$, use the flags of faces meeting $S$. Intersection with $S$
is monotone and pointwise below the inclusion. It factors through
the subdivision of the induced complex on $S$. Each flag is covered
because a vertex of its smallest face belongs to some part and
persists in the entire flag. This gives the two categorical pieces.

For a finite space of weak category one, the realization of its order
complex is contractible, so the local result applies. When the order
complex has dimension at most two, a dimension colouring of the face
poset gives at most three pieces, which suffices for weak category
at least two. The simplicial and finite-space comparisons transfer
the bound at the next subdivision. The componentwise bounds add.
[Question 6.3 and the comparison inequalities](https://arxiv.org/html/2609.39615v1#S6)
· [Simplicial approximation of homotopies](https://arxiv.org/abs/1701.07612)

## Thirteen-point cores and the first possible counterexamples

Question 6.3 holds through thirteen points. A connected space of
weak category one has a core whose order complex is mod-two acyclic.
At thirteen points a core with at most two maxima has an ordinary
two-cover. With at least three maxima the exhaustive search gives
12,282 mod-two acyclic core classes. Of these, 12,229 have an ordinary
two-cover. The other 53 have two categorical induced vertex parts.
The subdivision transfer turns each partition into a lower
two-cover of the second subdivision.

In those 53 classes the ordinary category is three in 51 cases and
four in two. All the mod-two acyclic classes in this census have
contractible realizations. A spanning tree in the order complex gives
the edge presentation of its fundamental group. Substituting a
generator that occurs exactly once in a relator eliminates that
generator and its relation. These substitutions eliminate every
generator. Integral elimination in the higher boundary matrices gives
only unit pivots, so the boundary images are saturated. The mod-two
homology test then forces zero reduced integral homology. Hurewicz
and Whitehead give contractibility. This identifies the category
triples of the 53 classes as (1,2,3) and (1,2,4).

For completeness the census orders the intermediate points by their
sets of lower and upper extrema, refining ties by a topological
ordering. It enumerates predecessor ideals within the orders admitted
by these profiles. Among all labels of the extrema, one minimizes the
sorted profile rows lexicographically. Swapping a first inverted
pair of columns in the lower or upper masks decreases this sequence.
This permits pruning by column order while preserving every
isomorphism class. Optional opposite-extrema relations never lie in
a triangle of the order complex. A cycle through an optional relation
would give nonzero mod-two first homology. Thus the optional
relations form a tree after contracting the forced components.
The Euler characteristic fixes their number, and the boundary
matrices check acyclicity. An unpruned optional-edge search gives
the same stream of 107,928 labeled presentations. Stable color
refinement followed by permutations within its classes decides
isomorphism exactly.

For weak category at least two, ordinary category at most four is
enough for Question 6.3. The double-strictness classification uses
a stronger structural comparison. Five or more maxima leave an
extremal partition into two categorical domains. With four maxima,
all but the profiles (3,4,6) and (4,4,5), in the order minima, maxima,
and middle points, also yield this partition. In these last two
profiles the catalogue of remaining incidence orders has 73 classes.
The two domains for 72 classes separate the minima from the maxima.
Adding optional comparisons from minima to maxima then preserves the
induced orders of both domains and every inequality in their
contractions. The last order is dual to the face poset of the
projective plane with K4 as its graph and its three quadrilateral
cycles as two-cells. Its weak category is three by cup-length and
dimension. Ordinary category is at most four, so it cannot have
both gaps strict.

The new Lean module checks the 53 and 72 categorical vertex
partitions and the lifting under optional opposite-extrema
comparisons. Enumeration completeness, order isomorphism,
contractibility, and the exact ordinary-category tests use the
mathematical and computational arguments above.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6)

## A four-cover through forty-one points

Every connected finite poset of at most forty-one points has a
categorical lower cover by at most four parts after its second
ordinary subdivision. Thus the factor-two conjecture in this range
can fail only for a connected component of weak category one.

Pass to a core. Let a, b, and m count its minima, maxima, and
intermediate points. At most four extrema on either side give the
result by the principal lower covers and subdivision of the dual.
Otherwise a,b ≥ 5. Every middle point has at least two minima
below it and at least two maxima above it. A minimum p and maximum
q specify two categorical blocks. The first uses all maxima and
middles above p. The second uses all minima and the remaining
middles below q. Within each block collapse the middle points
and the extrema incident to them toward the common bound. The
other extrema are isolated in the induced block and can move
independently to an ambient constant.

If the remainder has at most twelve points, two additional
categorical parts suffice. Every connected core on at most twelve
points has a two-cover at depth two. When one extrema count is
three, a popular bound sees all but at most two middle points.
With at least four extrema on the other side there is at most one
leftover. When both counts are three the leftover pair shares an
opposite bound. With at least four extrema on both sides, a common
bound for all but one middle suffices except for the four-middle
case with four extrema on each side, handled by the crossed
matching and cycle argument. The cases of at most two extrema
use the principal covers and duality. Core retractions preserve
the depth-two result. For a disconnected remainder, reuse the
two cover indices across its components and move their constants
along paths in the connected ambient poset.

To assemble the cover, for each vertex block take the flags of
chains meeting that block. Intersection with the block retracts
the chain poset onto its chains. The comparable maps induce
contiguities after subdivision. Pull back the two lower covers
of the remainder along this retraction at depth two. Every flag
is covered since the least chain of the flag meets some block.

Suppose that every choice of p and q leaves at least thirteen
middles. Greedy averaging leaves at most
$m(1-2/a)(1-2/b)$. For $s=a+b$, this is at most
$(41-s)(1-4/s)^2$. That function is below thirteen at $s=22$
and decreasing thereafter. By duality take $a\le b$, hence
$a\le10$ and $a\le b\le21-a$. Every minimum meets at most
$m-\lceil 13b/(b-2)\rceil$ middle points, or a choice of an
opposite maximum would leave fewer than thirteen. The excess
of lower incidences over $2m$ is at most
$(a-2)(41-a-b)-a(13+\lceil26/(b-2)\rceil)$.
Maximizing over the allowed values of $b$ gives
$-4,2,6,8,8,0$ for $a=5,6,7,8,9,10$. Check $b=a$ and the
breakpoints $6,7,8,9,11,15$ in range, since the expression
decreases between breakpoints.

At most four middles therefore have at least four minima
below them. With four, their lower profile sizes are four and
all other sizes are two. With three, the three profiles have
at least twelve incidences among at most ten minima. Choose
$p$ below two and $q$ above the remaining one if necessary.
With one or two, choose $p$ below the first and $q$ above the
second if necessary. The residual lower profiles now have at
most two sizes. Points of a fixed size are categorical because
comparable points have identical lower profiles. Send each
point to a chosen minimum below it and move the constants of
its comparability components to one ambient point. Thus the
residual profiles give the last two blocks.
[The finite-space category comparisons](https://arxiv.org/html/2609.39615v1#S2)

## Fourteen-point counterexample exclusion

Question 6.3 holds through fourteen points. At weak category one the
order complex of a connected core is contractible, so it is mod-two
acyclic. With at most two maxima, principal lower sets already give
a two-cover. With at least three maxima, the same profile, optional
comparison, and homology enumeration gives 2,404,458 presentations.

For 2,403,824 of these presentations there is a minimum $p$ and maximum
$q$ such that every middle point lies above $p$ or below $q$. Put
the middles above $p$ with all maxima and put the remaining middles with
all minima. The first induced domain contracts by lowering the assigned
middles and their incident maxima to $p$. Other maxima are isolated in
that domain and can move independently along ambient paths. The second
domain uses the dual contraction toward $q$.

The remaining 634 presentations give 52 isomorphism classes under
exact directed-graph isomorphism. Each class has two induced categorical
parts. The Lean checker verifies their 910 order-map changes and
transfers each partition to a categorical lower two-cover of the
second ordinary subdivision. The enumeration and isomorphism
classification are external calculations.

A separate pass deduplicates the full acyclic census by canonical
order tables and finds 206,265 classes. It constructs ordinary
two-covers for 204,596 classes and directly verifies categorical
partitions for the other 1,669. These checks confirm the bound without
using the common-extrema test to discard classes.

The four-cover above handles
components of weak category at least two. Passing to cores and adding
over connected components excludes any counterexample with fewer than
fifteen points. The unrestricted inequality remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6)

## Contiguity contractions of graph maps in a fixed target

For a finite graph, choose paths from one ambient vertex to the images of the original graph
vertices. On every oriented edge, assume that triangle moves replace the
mapped edge by the concatenation through the chosen ambient vertex.
The Lean theorem `GraphSubdivisionNullhomotopy.supported_graph_map_contracts`
gives a common depth beyond which composing any selection from the original
vertex supports with the graph map yields a contiguity contraction in the
fixed target. Each old edge becomes an interval. First replace the edge maps
relative to their endpoints. Then contract the two half paths sharing its
midpoint simultaneously, including at vertices shared by several old edges.

If each graph component induces the trivial map on fundamental groups and
the vertex images lie in one ambient component, choose the vertex paths
using a spanning tree in each graph component and a path from the common
base to its root image. The classical edge-path description of the
fundamental group gives finite move witnesses for this choice.
The Lean theorem takes those witnesses as hypotheses. This is the
fixed-target step for the three-dimensional approach to Question 6.3.

For a geometric nullhomotopy there is also a direct construction.
Place the subdivided graph vertices at dyadic points on their old edges.
The pullbacks of the target vertex stars have a common Lebesgue number
on the homotopy cylinder. A fine time mesh gives contiguous consecutive
rows because the labels on each subdivided face at adjacent times all
belong to a single target face. The bottom row is contiguous to every
selection from the original supports, and the top row is constant.
The Lean theorem `GeometricGraphTermination.realized_graph_map_contracts`
uses this construction with the affine realization of a simplicial graph map.

## Coface comparisons in the four-dimensional approach

The triangle-cone construction seeks a map from a region of the ordinary
collar into one further subdivision of its triangle parameter. The
ordinary retraction is an order map. If a chain-preserving comparison
map lies pointwise above it, updating in descending face rank yields
a contiguity chain fixed wherever the maps agree. The comparison
allows the new map to reverse a comparable pair of source vertices.

A failed coface extension in a complex with face sizes at most three
has a witness of at most three prescribed comparisons when starting at
a vertex. A prescribed coface incomparable with the partial choice
forces every solution to contain their union. Each feasible such union
adds a vertex.

When the vertex labels have at most three vertices, contain their
respective vertices, and form an inclusion chain on every source face,
the source retracts by one contiguity step onto a full graph subcomplex.
An inclusion-maximal label on each triangle equals the triangle. Its
vertex has every incident face inside that triangle, so simultaneous
replacement of one such vertex per triangle gives the retraction.
Vertices whose labels have at most two elements stay fixed. The
whole-cone partition needed for the four-dimensional bound remains
open. [Question 6.3](https://arxiv.org/html/2609.39615v1#S6)

## Ordinary face cuts and flag capacity

A colour-preserving simplicial map preserves and detects membership
in the ordinary two-cut collar. Taking image flags commutes with
both cuts, even when the map identifies vertices. The union of the
retracted nested flag is exactly the part of the original support
of the selected colour. With the chamber table and its interval
charts supplied, this transports the cut data through the four old
rank colours in the three-dimensional construction. If suitable
charts are given on all source faces, an interval contiguity chain
can be interpreted in each chart. At vertices fixed during the
chain the charts need only agree at the fixed value.

The three-dimensional chamber comparison uses recursive path
coordinates on the selected old graph. A subdivision vertex
gets the sum of the least and greatest coordinates in its face.
The coordinate of the actual two-cut retraction therefore agrees
with the height computed from the tetrahedral table. On an old
edge the two possible ranks orient the interval chart. On a
singleton support the table fixes both maps at its retained vertex.
These two cases glue the contiguity chain on the whole main region.
In each extra component, adjacency preserves the two selected old
vertices of the opposite colour. Its opposite retraction lies in
the subdivided edge on those two vertices. The categorical-cover
iteration also requires the map to the fourth subdivision and its
comparison with the graph map used for termination.

The four-dimensional cone argument uses a separate chain argument
to force an interface of nonzero degree to hit every target
triangle. The ranked-fibre bound in Lean
limits the distinct coface labels that any one chain can supply
when they must come from the same fibre. A second bound applies
to an isotone whole-flag assignment whose singleton values
record the actual retracted face. A target triangle of flags
starting with the singleton of a three-vertex face forces a
source chain with sizes at least three, four, and five. The
ordinary triangle cone allows only four vertices in a source
face. The weaker comparison with only containment in the largest
assigned face remains open.

For a synchronously subdivided coarsening ($f_{s+1}=\operatorname{sd} f_s$),
there is an obstruction at every depth $s\ge4$ when the comparison is
required to preserve the full old sides and their endpoints. The source
and target subdivisions of an old side are paths of equal length, so the
comparison on that side is the identity. At the singleton flag over an
edge $A$, maximal-face containment then forces a singleton face of the
preceding target to equal $A$. The same argument allows either direction
of comparison between consecutive flags.

## One round of two-colour graph refinement

Suppose that the inclusions of two induced colour regions admit contiguity
factorizations through properly two-coloured graphs. The join of these
graphs has a proper four-rank colouring. On each main region the
tetrahedral heights give a map into four ordinary subdivisions of the
corresponding graph after only three ambient subdivisions. Each extra
component contracts through one opposite-colour carrier edge. If the
ambient one-skeleton is connected, its constant can be moved to the
image of a chosen vertex of the main parameter graph. The Lean
construction gives both refined factorizations in the same colouring
and permits any vertex selector for the final parameter subdivision.

## Weak category one in dimension at most three

Let the order complex of a nonempty finite poset have dimension at
most three and contractible realization. Some ordinary iterated chain
poset of the original poset has a categorical lower cover by two
sets. This is the weak-category-one case of Question 6.3 in that
range.

Height gives a proper four-rank colouring of every chain. The two
pairs of ranks induce bipartite graph parameters whose inclusions are
nullhomotopic by restriction of the contraction. Each refinement adds
three ambient subdivisions and four parameter subdivisions. After
enough rounds, the extra parameter subdivisions give fixed-target
contiguity contractions. The original edge carriers transport them
to the synchronously subdivided ambient complex. Taking the face
neighbourhoods that meet the two final colours gives categorical lower
sets in an ordinary iterated chain poset.

The relative theorem applies to a nonempty subcomplex with a proper
four-rank colouring and a nullhomotopic realization inclusion in a
finite ambient complex with connected one-skeleton. It gives two
subcomplexes covering an ordinary subdivision of the source. Both
inclusions contract by contiguity in the ambient at that same depth.
This allows a categorical region of dimension at most three to be
split while keeping its contractions in a higher-dimensional ambient.

## Four categorical pieces from a star assignment

Suppose a finite complex has dimension at most four and every closed
vertex star can be assigned to one of two subcomplexes with nullhomotopic
realization inclusions. The first barycentric subdivision separates
the mixed-label and five-vertex faces from the remaining faces. Each
induced region has dimension at most three. On every monochromatic flag,
the old label set is constant, including at the isolated pure top faces.
The realization map sends a flag to the weighted average of its face
barycentres. It identifies every subdivided subcomplex with the original
one and permits the supplied homotopies to glue on the open fibres of
the label sets. In a connected ambient, the two relative two-piece covers
then pull back by the face intersections at a common ordinary subdivision
depth. The Lean theorem gives four categorical lower sets in the face
poset at that depth.

For a connected complex of weak category two, the Lean theorem proves
the star assignment from the categorical open cover. In the original
coordinate metric each barycentric subdivision shrinks the mesh by at
most four fifths. Once the mesh is smaller than the Lebesgue number,
each closed vertex star lies in one categorical open. The proof
transports the two homotopies to the subcomplexes of faces carried into
the respective opens. For a finite poset with connected order-complex
realization and order-complex dimension at most four, this gives four
categorical lower sets in some ordinary iterated chain poset.

## Three-piece bound for contractible complexes

For a nullhomotopic realization inclusion of a subcomplex of dimension
at most five, the one-sided tetrahedral refinement gives a paper
proof of a relative three-piece cover. The lowest two face ranks form
a bipartite graph. Fold the other ranks to one apex when reading the
tetrahedral colouring. The graph parameter gains four levels for
every three ambient levels, and the other parameter retains the
ambient depth. Its exceptions contract through single graph edges
and enter the next parameter as isolated vertices. At the terminal
depth the graph region contracts. The remaining parameter has
dimension at most three and gives two pieces by the relative theorem.
Pulling back through the meeting-face maps gives the three-piece
cover at a single ambient depth. The Lean theorem proves the absolute
version for every finite simplicial complex of dimension at most five
with contractible realization. The relative version above remains a
paper deduction.

In dimension four the two-piece bound for contractible realization
remains open. A PL four-ball with 19 vertices and 69 maximal simplexes
admits a three-piece cover with strongly collapsible intersections
for which each pairwise union contains a domination-free ambient
retract. The retracts persist under common subdivision, so every
pairwise union remains noncategorical. This ball has another
two-piece cover obtained by redistributing parts of the original
three pieces.


## Categorical covers across one elementary expansion

Suppose the retained complex has a categorical two-cover on its
given triangulation and the expanded complex is connected. The Lean
theorem gives a categorical lower cover of size two for the face
poset after two ordinary barycentric subdivisions of the expanded
complex. For a mixed attachment, take the vertices omitted by the
old attaching facets assigned to the second piece. They form a
face in the first piece and belong to every old attaching face
exclusive to it. This face supplies the contiguity comparison for
the two new face vertices. A monochromatic attachment leaves a
separate categorical edge in the opposite first-subdivision region.

The corresponding transport of an arbitrary inherited cover
on a positive-depth subdivision is known here for a triangular
expansion by a paper argument with rooted trees and the planar dual.
In dimension four the same colouring rule can fail at every common
depth. Linked curves in the old trace can become nullhomologous in
the new colour, preventing any endpoint map that fixes the old
trace. It remains open whether a different colouring or a
contraction that moves the old trace gives a general transfer.


## Exact intersections across an attachment

Suppose the retained subcomplex is full and has a prescribed two-piece
cover. One further ordinary subdivision gives an exact categorical
extension when the attachment and one old piece are categorical
together. When the attachment and both old pieces are individually
categorical, there is an exact extension with three pieces, with the
third disjoint from the retained subdivision. More generally, if a
categorical cover by full subcomplexes contains the corresponding
prescribed old pieces, one further ordinary subdivision gives the
prescribed intersections without increasing the number of pieces.
The proofs intersect each retained face with a vertex set and compare
this order map with inclusion by a finite contiguity chain.


## Two categorical pieces across a mixed simplex attachment

Let the retained complex have two prescribed categorical pieces.
Choose a vertex of the attaching simplex and two disjoint nonempty
blocks of its other vertices. In each piece the faces inside the
simplex restrict to the corresponding horn, and each exterior face
uses only the chosen vertex and its own block among the simplex
vertices. The second subdivision has two full categorical regions
containing the prescribed pieces. A forbidden image in the chart
for one block requires a nonempty original face in that block.
Both exclusions cannot occur along a single face chain, since the
two blocks are disjoint. The retained region of each chart retracts
to the horn by adjoining the chosen singleton and deleting the top
face where needed. The comparisons fix the subdivided horn and
extend over the old piece. The full-cover extension theorem gives
exactly the prescribed old intersections at depth three.


## Exact extension across a shelling step

Suppose the retained triangulation already has a categorical
two-cover and one simplex is attached along a union of its facets.
The cover extends with both exact old intersections after three
ordinary barycentric subdivisions in the same ambient. At the second
subdivision the two induced regions need only cover vertices. In
the mixed case, use the face formed by the omitted vertices of the
facets in the second old piece. The first region can insert this
anchor into its new chains even if it lies in both prescribed pieces.
The second region cuts its chains by the second old piece. In the
monochromatic case connectedness suffices to move the constants for
the disjoint new and old components to a common vertex. A last
ordinary subdivision covers the remaining mixed flags and preserves
the prescribed intersections.

## Weak, stable, and ordinary category of a four-dimensional product

Let (P) have facets `012, 015, 023, 035, 145, 234, 345` and let
(X=F(P)\times F(P)), where (F(P)) is the poset of nonempty faces.
The realization is a PL four-ball since (P) is the boundary of an
octahedron with the relative interior of the face `124` removed.
Thus the weak category is one.

Lean gives ordinary category three. Deleting one boundary edge and its
unique triangle gives each of three categorical lower sets in the factor.
Every face is retained in at least two sets, so three corresponding
rectangles cover the product. With only two colours, the nine pairs of
exceptional triangles force a whole boundary cycle in a coordinate
slice of one colour. The three original vertices of that cycle remain
fixed under every step of a comparable order-map fence.

Lean also verifies a partition of the 484-point product core, obtained
by deleting the three up-beat boundary edges in each factor. Six
pointwise comparisons contract each colour in the product order.
Pullback along the beat retraction and the ordinary subdivision cover
theorem give two categorical lower sets after two subdivisions.
Lean proves that two is the minimum over all ordinary subdivision depths.
The subdivided product retracts onto a coordinate slice. A contraction of that
slice would give a contiguity chain on its order complex by choosing vertices
in the images of singleton faces. The chain would fix two distinct original
vertices of the subdivided boundary, which rules out a constant endpoint.
Barmak and Minian's strong-collapse reflection theorem gives a second proof
of the lower bound.
This determines ((\operatorname{cat}_w,\operatorname{cat}_s,
\operatorname{cat})(X)=(1,2,3)) for this product. The general inequality
in Question 6.3 remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6) ·
[Strong homotopy types, nerves and collapses](https://arxiv.org/abs/0907.2954)

## A categorical cover transport obstruction at every ordinary depth

In a four-dimensional complex obtained by adding one simplex and its free
tetrahedral facet, the retained first subdivision has a disjoint vertex
partition into two induced categorical regions. Either assignment of the new
chamber barycentre forces a six-edge cycle in the chosen region. A retraction
projects that cycle to a subdivided two-dimensional complex in which two
original cycle vertices stay fixed throughout every contiguity chain.

The same witness subdivides through every later ordinary depth. For either
colour, any full region containing its retained part and all exterior vertices
contains that subdivided witness. Thus any full categorical two-cover
containing the inherited regions must distribute the exterior between its
pieces. The arbitrary contractible four-complex case of Question 6.3 remains
open. [Question 6.3](https://arxiv.org/html/2609.39615v1#S6)

## Unbounded categorical cover size after one subdivision of powers

A finite poset with a monotone rank and a finite alphabet of full-rank
chains admits a rank-aligned chain for each word of letters. Assume each
letter is a section of the rank and every nonempty chain of the factor
fits in a letter. If the factor's first subdivision has no one-piece
categorical lower cover, then for every (k) the first ordinary subdivision
of some finite power needs more than (k) categorical lower sets.

Colour each rank-aligned chain by a lower set containing it. A
Hales–Jewett line fixes some of the coordinates and varies the rest
together. At each fixed coordinate use the chain element of the given
rank, and at each variable coordinate use the element of the factor.
The resulting order embedding puts every chain of the factor into the
same lower set. Projection at a variable coordinate splits that
embedding, so a contraction of that set would contract the subdivided
factor.

For the seven-triangle disk, rank is face cardinality minus one.
Every chain extends to a vertex–edge–triangle flag, and the persistent
boundary obstruction excludes a one-piece cover. The Lean theorem
applies to finite powers of this one factor. All these powers have weak
category one by realization of products. The stable category also
allows further subdivisions, and the proof gives an obstruction at
one fixed depth.

The rank hypothesis can be removed from the conclusion about finite
powers. For a finite poset (X), take the number of points in the
principal ideal of each point as its section rank. In the enlarged
poset of pairs (x,i), require (x≤y) and a strictly increasing rank
for different first coordinates. All finite chains can be completed
through the missing ranks by repeating a first coordinate. The section
and projection split, and raising a rank to its maximum with the
section rank compares both the identity and the section–projection
composite to one order map. These comparisons survive products and
the first ordinary subdivision. The rank-aligned Hales–Jewett theorem
therefore gives unbounded one-step categorical cover size for the
powers of any finite poset whose first subdivision has no
one-piece categorical lower cover.


## Two colours on the restriction faces of a shelling

In a finite connected complex, suppose a shelling admits a fixed vertex
two-colouring for which every nonsingleton restriction face uses both
colours. Then the first subdivision of the face poset has a categorical
lower cover by two sets. For a weakly contractible realization this gives
the bound in Question 6.3 under the colouring hypothesis.

A shelling step introduces precisely the faces of the new chamber
containing its restriction face. A restriction face using both colours
introduces no monochromatic faces. A singleton restriction face
introduces a new vertex. Its monochromatic simplex can fold into the old
region when it has an old vertex of the same colour. Otherwise its
isolated vertex contracts along the ambient one-skeleton. Thus the
inclusions of the two induced colour complexes contract by contiguity
throughout the shelling in a fixed final ambient complex. The colour
partition yields the two lower sets at a common subdivision depth.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6)

## Reduction to weakly contractible finite spaces

Fix a positive integer \(b\). The inequality
\(\operatorname{cat}_s(X) \le b\operatorname{cat}_w(X)\) for all finite
nonempty spaces is equivalent to the bound \(\operatorname{cat}_s(X)\le b\)
for finite weakly contractible spaces. The case \(b=2\) is Question 6.3.

Take a weak categorical open cover with \(a\) members. At one ordinary
subdivision depth the closed stars are subordinate to those opens, giving
\(a\) subcomplexes with nullhomotopic inclusions in the subdivided order
complex. The arbitrary-dimension mesh estimate and this choice of
subcomplexes are formalized in `LebesgueStarAssignment`.

For each region, pass to its face poset and take the inclusion into the
ambient face poset. `WeaklyContractibleFactor` factors this order map
exactly through a finite poset with contractible order complex. It uses
a finite fence after precomposition by a chain-maximum projection,
then attaches a mapping cylinder to carry the original map into the
factor. The equality of the composite with the original inclusion
is preserved by ordinary subdivision. `WeakCategoryOneReduction`
moves the finitely many factor covers to one common depth and
assembles the product cover of size \(ab\). The reverse implication
takes the whole of a contractible realization as one categorical
open set. Lean checks this equivalence for each natural number \(b\).
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

For the universal bound, shellable PL balls of unrestricted dimension
suffice. Embed a finite complex with contractible realization as a
subcomplex of the simplex on its vertices. Extend the identity over the
missing faces in increasing dimension, using relative simplicial
approximation on each face with its already triangulated boundary fixed.
This gives a triangulated PL ball which retracts simplicially onto the
original complex. The retraction survives passage to face posets and
ordinary subdivision. Every PL ball admits a shellable derived
subdivision. Equivalently the universal bound may be tested on
non-evasive complexes. For a complex with contractible realization,
Adiprasito and Benedetti make its actual product with a cube collapsible,
and its face poset retracts onto the original face poset. Further ordinary
subdivisions give a non-evasive complex. These equivalences use the
classical subdivision and collapse results below. The equivalences involving shellable balls and non-evasive
complexes use paper proofs with relative approximation and the cited
results on subdivision and collapse.
Question 6.3, the case \(b=2\), remains open.
[Adiprasito and Benedetti](https://arxiv.org/abs/1202.6606) ·
[Barmak and Minian](https://arxiv.org/abs/0907.2954)

## An obstruction to mixing all shelling restriction faces

In a facet shelling starting from a simplex, mixing every nonsingleton
restriction face makes each monochromatic induced graph chordal. A mixed
restriction introduces no monochromatic face. A singleton restriction can
add one vertex whose old same-colour neighbours form a clique. In
particular, a monochromatic induced four-cycle would have to survive back
to the first simplex, where it would have a diagonal.

The first barycentric subdivision of any complex with a nine-vertex face
contains an induced complete tripartite graph with three vertices in each
part. Partition the nine vertices into three triples. In each part use the
faces consisting of one vertex of that triple together with all vertices in
earlier triples. Comparability holds exactly across parts. Two parts have
the same majority colour, producing the monochromatic induced four-cycle.
The Lean proof uses the restriction-interval hypotheses of
`ShellingColourCriterion` and proves the obstruction directly. Since
barycentric subdivision preserves dimension, the obstruction applies at
every positive iterate in dimension at least eight. For instance it
applies to every iterate of the first subdivision of the eight-simplex.
That complex is a cone, so its categorical covering number is one.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6) ·
[Multipartite posets in Boolean lattices](https://arxiv.org/abs/2204.03010)

## Coherent triangulations of a simplex

The universal ratio bound in Question 6.3 can be tested on the face
posets of coherent triangulations of a simplex. For a finite
contractible complex, take its first subdivision as a full subcomplex
of the barycentrically triangulated simplex on its original vertices.
Extend a contraction by the homotopy extension property to obtain a
continuous retraction. Near the full subcomplex, adjust it to normalize
the barycentric coordinates supported on that subcomplex. Relative
barycentric subdivisions fix the full subcomplex. The total
off-subcomplex barycentric weight decays on all cells meeting it, and
ordinary mesh bounds apply on the other cells. Vertex-star labels
then give a simplicial retraction fixing the retained subcomplex.
Every relative subdivision is a sequence of stellar subdivisions and
preserves coherence by lowering the lifted height of each inserted
vertex sufficiently little. The exact retraction transports a
categorical cover at the same depth. This is a paper-level reduction.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6) ·
[Relative simplicial approximation](https://doi.org/10.1017/S0305004100037415)

## Fixed-target approximation in arbitrary dimension

A nullhomotopy of the affine realization of a simplicial map gives a
finite contiguity chain after sufficiently many ordinary subdivisions
of its source. The same threshold works for every later depth and
every vertex selector supported in the original carriers. The
constant can be taken at the same vertex of the target for all these
choices. In `SimplicialNullhomotopyApproximation`, iterated barycentric
averaging gives zero coordinates outside the original carrier, and
the uniform mesh estimate brings an entire source simplex within
the cylinder's Lebesgue radius.

## From realization nullhomotopies to finite order-map fences

At each step on a nonempty chain, taking its maximum chooses a vertex
in the original carrier. The same choice on a face sends the images
of all its vertices to points below the image of its maximum. After
fixed-target approximation and passage to face maps, taking the
target maximum therefore gives the exact composite of the original
order map with the repeated chain-maximum projection.
`OrderComplexNullhomotopy` proves that this composite belongs to the
fence class of a constant at every sufficiently large source depth.

The mapping-cylinder proof also uses that a homotopy-equivalent
inclusion of a finite realized subcomplex is a strong deformation
retract. `RelativeDeformationRetract` formalizes this step using
subcomplex homotopy extension twice. The first extension obtains a
strict retraction. The second extends an out-and-back path contraction
in the compact-open path space, so the deformation fixes the
subcomplex pointwise. Identifying the realized maximum projection
with the subdivision homeomorphism up to homotopy, and assembling
the finite cylinders, remain separate parts of the factorization.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6) ·
[Non-Hausdorff mapping cylinders](https://arxiv.org/abs/1005.0538)

## Prescribed subdivision depths in coherent four-balls

For each depth \(d\), there is a coherent triangulation \(T\) of a
four-simplex with \(\operatorname{cat}(F(\operatorname{sd}^d T))\ge 3\).
The construction surrounds a retained torus by a layered radial collar,
refines the far collar with the torus fixed, and then embeds the cone on
the torus as an exact simplicial retract of a coherent simplex
triangulation. A contiguity contraction either stays in the collar or
has a last row before first exit. In that row, the projected image of
each torus component fits inside one open vertex star. A categorical
two-cover would therefore give two topologically categorical pieces
of the torus, whose coordinate classes have nonzero cup product.

The same proof with a product of \(k\) circles gives a lower bound of
\(k+1\) in dimension \(2k\) at each prescribed depth. One extra
subdivision gives collapsible flag examples by Adiprasito and Benedetti.
A partition of the vertices into \(k\) categorical induced subcomplexes
yields an actual cover after one more subdivision, using the regions
of faces that meet each colour. Thus neither such a partition nor a
categorical cover has a uniform depth bound in this class. The example
varies with the prescribed depth. The existence of a suitable depth
for each individual input is the remaining question. These lower
bounds are proved at the paper level.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6) ·
[Collapsibility of barycentric subdivisions](https://arxiv.org/html/1709.07930#S4.SSx1.Thmtheorem3)

## Face-rank parity can fail at every depth of a fixed triangulation

There is a coherent triangulation \(T\) of a triangle such that at every
positive ordinary subdivision depth the odd-cardinality face vertices
induce a noncategorical subcomplex. Take the cone from an interior
point to the three boundary edges and stellarly subdivide two of the
triangles at interior points. Each of the six vertices belongs to at
least three triangles, and each triangle has at most one boundary
edge. To realize the two stellar subdivisions coherently, lift each
new point below its triangle's affine lifting plane and above the
other planes at that point.

In the subdivision of this disk, keep the small triangles whose flags
use interior edges. Each old boundary edge \(xy\) is replaced by the
path \(x,b_F,y\), where \(b_F\) is the barycentre of its unique incident
triangle \(F\). Each triangle still has at most one boundary edge.
An old boundary vertex incident to \(t\) triangles now meets \(2t-2\);
old interior vertices meet twice as many, and all retained new
vertices meet four or six. Iterating provides a disk with these
incidence properties inside every ordinary subdivision of \(T\).

The order complex on the singleton and triangle faces of each retained
disk lies in the odd colour at the next depth. Any map contiguous to
its inclusion fixes every triangle, because it must remain comparable
to the three singletons of that triangle. It fixes every singleton
as well, because the intersection of its incident triangles is exactly
that singleton. The inclusion therefore has no nonconstant contiguity
step. The starting triangulation itself admits an unrestricted
categorical two-cover by separating one stellarly subdivided triangle
from the rest. Each side contracts by a cone or a dominated-vertex
deletion followed by a cone.

The same obstruction holds for a fixed coherent four-simplex
triangulation. Affinely retract the four-simplex onto its triangular
face by sending both extra vertices to one corner. The inverse images
of the triangles of \(T\) form a coherent polytopal subdivision, from
the coherent lifting function of \(T\) composed with the retraction.
A generic small lifting perturbation triangulates these cells without
adding vertices to the triangular face. Each cell vertex retracts to a
vertex of \(T\), so the retraction is simplicial. Its ordinary
subdivisions are still exact retractions. The embedded odd piece of
the triangular face keeps its ranks at each depth, and any contraction
of the larger odd piece would restrict and project to one of that
triangular piece. These are paper-level obstructions to the parity
rule. The existence of some categorical two-cover at an
input-dependent depth remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Forest covering numbers in a collapsible two-dimensional family

Let (G) be a finite nonempty simple graph of minimum degree at least
two, with forest covering number (a(G)). For every edge (uv) insert
a private vertex (x_{uv}) into the triangle (puv) of the cone on
(G). This replaces it by (uvx_{uv},pux_{uv},pvx_{uv}) with the same
apex (p) for every block. The base edge (uv) is free in (uvx_{uv}).
Deleting all these pairs leaves the cone on the graph with each edge
subdivided once. In particular the thickened complex is collapsible.

A categorical subcomplex cannot contain a cycle of original edges.
At any cycle vertex (u), the two incident edges force its first
possible image to lie in the intersection of their unique triangular
cofaces, which is the singleton (u). The same argument fixes the
cycle at every contiguity step. Conversely a forest piece contains the
three triangles of each of its edges and all the radial edges (pv).
Deleting a leaf by domination by its edge midpoint, then deleting the
midpoint by domination by (p), contracts the piece. Thus its ambient
simplicial category, in the unreduced convention, is exactly (a(G)).

The nonempty closed faces under intersection of all containing facets
form a poset (P_G). Exactly the original edges are nonclosed, with
each edge closing to its private triangle. The original singleton
vertices and the private triangular maxima of any cycle are fixed
throughout every order fence starting at the inclusion of a lower
set containing the cycle. In an upward step the maxima are fixed and
their intersections force the singletons. In a downward step minimality
fixes the singletons and a closed face containing both endpoints must
contain their whole triangular maximum. The lower sets formed from
forest pieces are retracts of the face posets of those pieces by the
face closure, so the ordinary category of (P_G) is (a(G)).

Each triangular maximum in (P_G) has as its strict lower order
complex the subdivision of the path (u,x_{uv},v). In the first
ordinary subdivision the two pieces contain the common cone-face
region and take one side of each of these paths respectively. Each
new maximum folds to the chosen edge face in its piece. This gives
intrinsically contractible categorical lower sets at common depth
one. The weak category is one by the collapse and the extensive
face closure. The frozen cycle excludes ordinary contractibility,
which subdivision reflects, so the stable category is exactly two.
The relative cover construction works in any finite poset when every
maximal chain under an added maximum lies in one prescribed region
and contains its chosen dominator. Lean also checks equality of the ordinary categorical cover number
and arboricity for every graph with an edge, and the categorical
two-cover at depth one for every finite simple graph.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Category of graphs](https://arxiv.org/abs/1605.01322)

## Necessity of the maximal-chain condition for relative extension

Suppose the two pieces in the first chain subdivision extend prescribed
categorical lower regions, with exact old intersections. Require each
order homotopy into its old region to fix that region throughout. For
each chosen maximum with a strict predecessor, each side covering a
maximal chain through that maximum must have a common strict predecessor
in all the maximal lower chains it covers. A downward comparison
cannot move the singleton of the maximum. In the first upward comparison
that moves it, each assigned maximal chain through the maximum still
contains its fixed old lower chain and the maximum. Maximality then
keeps those chains unchanged and forces every new member of the image
singleton to belong to all their strict lower parts. Together with the
insertion and deletion construction this gives an exact criterion for
relative extension at the first subdivision.

For a \(d\)-simplex horn, the \(d\) facets supply a transversal of its
maximal lower chains. For the opposite bound, index the vertices
opposite the cone vertex cyclically. In the facet omitting vertex \(i\),
start at vertex \(i+1\), add the remaining non-cone vertices in cyclic
order, then add the cone vertex. This gives \(d\) disjoint maximal
chains. When \(d\geq 3\), adjoining a maximum over the horn therefore
requires at least three regions at the first subdivision if the
homotopies fix the entire inherited parts. The restriction on the
homotopies is essential to this lower bound.

There is a paper construction at depth two when both inherited
pieces equal the whole old region. One lower set consists of flags
whose chains all meet the old poset. Intersect those chains with the
old poset and lift the resulting comparison through subdivision.
The other lower set consists of old flags and, separately for each
new maximum, flags whose chains all contain it. Each new component
contracts by inserting the singleton of that maximum. Its terminal
value then follows the edge to the singleton of any strict
predecessor. These comparisons fix the old flags throughout. Every
flag missed by the first set contains a new singleton and hence
belongs to the second. If the old inclusion is categorical, both
pieces are categorical at the common depth. For the horn this
attains two pieces exactly one subdivision after the first-depth
obstruction.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Compatible homotopies across a lower cover

For two lower regions covering a face poset, suppose the images of
every shared input face have nonempty intersection. Keep the regional
map on its exclusive inputs and take the intersection on the overlap.
The resulting order map is the greatest ambient map bounded above by
both regional maps on their respective domains. Compatibility survives
enlarging either regional map, so consecutive pairs with independent
comparison directions have a compatible common upper pair. Gluing
through these pairs gives an ambient homotopy. A common constant
endpoint contracts the ambient face poset. Connectedness also suffices
when the terminal constants differ.

Consequently any such schedule of two regional contractions in a
noncontractible ambient face poset has a stage with disjoint images of
a shared singleton. At a stage with disjoint images of a shared face,
every vertex of that face is already a shared singleton with disjoint
images, by monotonicity of both regional maps. The obstruction persists
at every ordinary depth of a complex whose face poset remains
noncontractible under subdivision. It constrains the overlap of the
regional homotopies in Question 6.3.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Strong homotopy types, nerves and collapses](https://arxiv.org/abs/0907.2954)

## Sharp relative covering numbers for a simplex expansion

For a \(d\)-simplex with \(d\geq 2\), consider its horn obtained by
removing the top simplex and the opposite facet. A relative piece
contains the entire subdivided horn and contracts into it through
order maps that fix it throughout. Lean proves that the order model
adjoining a greatest element to the horn needs exactly \(d\) such
pieces at the first chain subdivision. There is one piece per facet.
Lean also constructs two relative pieces after the second subdivision
for arbitrary simultaneous attachments of maximal elements with
strict predecessors.

For the literal simplex expansion, deleting the free facet is an
order retraction which replaces it by the top simplex. It fixes the
horn and compares with the identity. Subdivision lifts the comparison
relative to the horn, so relative covers transfer both ways. A
single piece is impossible at every depth. Partition the vertices of
the missing facet into two nonempty faces. In the first subdivision
their distance is two through the missing facet, and in the horn it
exceeds two because there is no common comparable face. Ordinary
subdivision doubles both distances. A relative retraction would fix
the two faces and would have to increase their distance. The depth-zero
cover is impossible for the same reason, because any lower set
containing the greatest element is the whole poset. This paper
argument yields an exact sequence of relative covering numbers:
no finite cover at depth zero, \(d\) at depth one, and two at every
later depth.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Extending two inherited traces across a cone

Suppose the ambient poset is covered by two lower regions. The retained
region retracts onto the old poset by an order-map fence fixing the old
points. The other region is a cone face poset, and the retained
retraction identifies the intersection with the cone base and the
specified old interface. Each of the two prescribed old lower regions
then determines a trace on this base. For an adjoined maximum, Lean
constructs this decomposition at every positive ordinary depth. At
the next depth, the chains of cone faces containing the apex form
the next cone. The cone faces other than the apex singleton enlarge
the retained region after subdivision. Erasing the apex identifies
the two regions' intersection with the subdivided old interface.
For an elementary simplex expansion after deletion of its free
facet, this interface is the subdivided horn.

If the first trace is full, an exterior face that meets its vertex set
can first be trimmed to those vertices while retaining the apex. It
then drops the apex to land in the first trace. The other exterior
faces, including the apex singleton, can be handled by a vertex in the
second trace that spans every nonempty base face supported entirely
outside the first trace. These comparisons preserve every old point
assigned to their respective piece.

Lean converts the resulting point cover into a lower two-cover after
two ordinary subdivisions. Each piece meets the twice-subdivided old
region exactly in its twice-subdivided prescribed old region, and the
relative fence fixes that trace throughout. If the old inclusions are
categorical, their lifted contractions make the new pieces categorical
at this same depth. The unconstrained connected mixed-interface
extension remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Moving the anchor inside the cone base

The exclusive faces can move before the apex is removed. On the
second retained region, take an order fence from the identity through
self-maps that send each wholly exclusive base face inside the
actual cone base. Extend a row by coning each moved base face and
fixing the apex. A retained point below a coned face is below its
base, which makes this extension monotone. At the endpoint, insert
an anchor spanning the moved faces in the second trace, then remove
the apex. The resulting map lands in the second retained region.

The two categorical point regions can have moving old points in
their contractions. Two ordinary subdivisions still give exact old
intersections. In the chain construction, require wholly old chains
to lie in the prescribed old piece, and trim every chain to the
points of its assigned region before applying the lifted categorical
contraction.

For a positively subdivided example, take the old path from vertex
0 to vertex 6, the horn subpath from 0 to 4, and the two old regions
from 4 to 6 and from 0 to 4. The exclusive subpath has disjoint
edges `01` and `23`, so no vertex spans both. Folding 0 onto 1
and then 1 onto 2 moves the exclusive subpath into the edge
`23`, where vertex 3 serves as anchor. For general shellings the
remaining problem is to find a compatible deformation in the
retained piece for each new horn.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Alternating contacts obstruct relative point covers

Colour the six edges of a path alternately, with both endpoints of
each edge in its colour. In the cone on the path, any point region
with a relative order retraction fixes its assigned old points.
A region containing the apex can therefore meet coned faces over
at most one of its old components. The colour receiving the apex
has two interior edge components. All the coned faces over at least
one of these edges must lie in the other region. They form a
comparability path between the edge's endpoints, which lie in
distinct components of the other old region.

Lean proves the obstruction for any pair of exterior paths with
these comparison and contact properties and verifies the six-edge
cone. The proof permits arbitrary assignments and overlaps of the
point regions. Subdividing the base intervals before forming its
cone preserves the same component argument. The obstruction
concerns retractions fixing the old points at the point-cover stage.
The categorical extension problem with moving old points or further
subdivision of the entire cone remains open in general.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Separating the flags at the cone apex

Suppose the first old region together with the actual subdivided
horn is categorical. In the inherited cone chart, assign all coned
faces other than the apex singleton to the first point region.
Erasing the apex retracts them into the base. The retained
retraction then maps the first point region into the union of the
first old region and the actual horn. The second point region is
the retained preimage of the second old region.

In the twice-subdivided poset, use the chain-trimming construction
for both point regions, requiring wholly old chains to be supported
in their assigned old region. A flag missed by both has least member
the singleton chain of the apex. Every member of that flag contains
the apex singleton as a point of the original poset. The full region
of flags with this property is a lower summand that can be placed
in the second colour. Its allowed chains are disjoint from the
second retained region's allowed chains, so there are no comparisons
between the two corresponding flag regions. Their
categorical contractions can run independently, and ambient
connectedness connects their terminal points.

Lean verifies this exact categorical two-cover after two further
ordinary subdivisions at every positive input depth. The criterion
can hold even when the exclusive faces belong to different
components of either prescribed colour, as on a standalone horn
with alternating path intervals. The problem of arranging the
hypothesis at successive embedded horns remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

A paper example shows that the union condition can fail for both
colours at every depth. Take two stellarly subdivided triangular
fans with rims `abs` and `bcs`, and glue them along `bs`.
Attach triangle `abc` along the horn `ab` and `bc`.
The two old pieces consist respectively of the fan cap over
`ab` and the two other right caps, and the cap over `bc` and
the two other left caps. Each cap and each two-cap strip folds
to `b`, and the two parts of each old piece meet at `b`.
Adding the horn to either old piece completes the rim of the
opposite fan. The expanded disk retracts onto that fan by
sending the other fan's vertices off the common edge to `b`.
Each fan rim has persistent combinatorial rigidity under ordinary
subdivision. Its two incident rim edges at a vertex have distinct
triangular cofaces and share only that vertex among their common
admissible images. Consequently neither enlarged piece has a
categorical inclusion at any common ordinary depth.

The prescribed cover nevertheless extends after one ordinary
subdivision in this example. In the subdivided new triangle, cut
along the path from `b` through the triangle centre to the midpoint
of `ac`. Give the three small triangles on the `ab` side to the
first region and the other three to the second. In each half the
midpoint of `ac` is dominated by the endpoint of `ac` on that side.
After deleting it, the triangle centre is dominated by the midpoint
of the old edge on that side. These two deletions fix the old edge
and extend by the identity on the corresponding retained region.
Thus both categorical contractions preserve their prescribed old
intersections.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Contracting a retained piece into the exclusive cone

Suppose the first trace is full in the actual horn and the first
old piece is ambient-categorical. The second retained piece contains
the horn faces with no vertex in that trace. Assume it has an order
fence into this exclusive base that fixes the base throughout. The
exclusive cone meets the second retained piece exactly in that base,
so the fence extends by the identity on the cone. At the endpoint,
adjoining the apex to each image face puts all images above the apex
singleton, giving an ambient contraction. On the first side, trim
the coned faces that meet the first trace to their vertices in it.
Lean checks that the resulting point regions give a categorical lower
cover with both old intersections exact after two ordinary subdivisions.

For a paper example, take the retained complex `[aw] * ∂[bcd]`
and add the tetrahedron `abcd`. In the first subdivision, partition
old vertices by whether their original faces meet `{a,w}` or
`{b,c,d}`, allowing overlap. Every chain lies in at least one piece
because its least face meets one of the two blocks. On the second
piece, intersection with `{b,c,d}` gives a relative deformation to
the subdivided boundary circle of `bcd`. This circle is a retract
of the second piece, and its homology class dies upon adjoining its
cone. A map back to the second piece whose restriction is homotopic
to its identity there would make its inclusion split injective on
homology. Thus contraction into the cone applies in this example,
where the return to the retained piece is obstructed at every depth.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Low cycle rank in the facet dual graph

Let a cluster of facets attach to the retained dual graph through a
single separating facet. A path of facets containing an old vertex
must cross the cut at that separating facet, so every shared vertex
of the cluster lies in it. If the cluster facets have a common
vertex, send each new vertex to that vertex and fix all retained
vertices. Taking the union of a face and its image gives the middle
map of a relative order fence. Iterating these folds reduces the
complex to a chosen root. Two cones covering the root pull back to
two categorical lower sets on the original face poset.

One way to find the common vertex uses codimension-two link cycles.
If two cycles share a dual edge, their codimension-two faces lie
in the same ridge and differ in at most one vertex on either side.
An ordered family of `r` cycles in dimension `d`, each after the
first sharing a dual edge with an earlier cycle, has at least
`d - r` common vertices among its codimension-two faces. If it
covers the cluster and `r < d`, this supplies the common vertex.
Lean checks the intersection argument, the separating-facet fold,
its iteration, and the pullback of two root cones.

For a triangulated PL ball, the interior dual cell complex is a
deformation retract of the interior. In barycentric coordinates,
discard the weights of the boundary faces and renormalize. The
dual two-cells are disks around the interior codimension-two faces,
and their boundaries generate the mod-two cycle space of the
facet dual graph. Within each cyclic block, choose a basis among
those link cycles. Their edge-overlap graph is connected. Otherwise
the basis components use disjoint edge sets, and every simple cycle
must lie in one such set, since a simple cycle has no proper
nonempty even subgraph. In a cyclic block any two edges lie on a
common simple cycle. Thus the basis admits the required order.

It follows by a paper argument that if each block has cycle rank
less than `d`, a triangulated PL `d`-ball with `d ≥ 2` strongly
collapses to any chosen facet. Every vertex support is connected
in the dual graph by ridge-connectedness of its link. Prune leaf
blocks successively, keeping their separating facets. Bridges
already have a common ridge. This includes cactus dual graphs
without a shellability assumption and permits overlapping cycles.
If just one block has cycle rank `d`, keep it as the root. Remove
a leaf from a spanning tree of its basis overlap graph. The
remaining `d - 1` cycles generate a cone, and the leaf cycle
generates a second cone. This gives the factor-two bound for the
face poset already on the given triangulation. The construction
also handles several rank-`d` blocks if each has a basis leaf
whose removal leaves all its separating facets in the main cone.
This holds when each such block meets the block-cut tree at just
one separating facet. All main cones then fold together along
those facets. Omit the shared faces from the secondary cones, so
their remaining point regions have no comparisons across blocks.
The separate contractions and the double-subdivision transfer
give a categorical lower two-cover. In general, separating
facets can require incompatible choices of basis leaf.

A five-vertex disk shows why relative folding alone cannot handle
all rank-`d` blocks. Its triangles have shelling order `012`, `013`,
`124`, `134`, `023`. The dual graph is a theta graph of cycle rank
two. The outside vertices `0` and `3` each have themselves as the
sole vertex common to all their incident triangles. To test a
contraction fixing the vertices of `124`, attach a separate
triangle boundary at each fixed vertex. A relative contiguity
chain extends by the identity on these boundaries. In the enlarged
complex every vertex satisfies the maximal-face rigidity criterion,
which fixes the original vertices through every common ordinary
subdivision depth. Thus no such chain can land in `124`. This
paper example leaves two-cover constructions with moving traces open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Dual cells in Hatcher, §3.3](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf) ·
[Strong collapses](https://arxiv.org/abs/0907.2954) ·
[The tree-dual case](https://arxiv.org/abs/1102.0856)

## Two cones at one prescribed separator

For a rank-`d` dual block, choose a leaf in a spanning tree of the
overlap graph of a link-cycle basis. Let `R` be the codimension-two
face of that leaf cycle, and let `a` be a common vertex of the
remaining cycles. If `a` lies outside `R`, the leaf cycle meets the
other cycles across the ridge `R ∪ {a}`. It has two facets at this
ridge. Every face has connected dual support, by ridge connectivity
of its link. A path in this support from one side to the other must
pass through a shared facet, since the two cycle families cover
every edge of the block. The intersection of the two cones is
therefore exactly the subcomplex generated by the two shared facets.

If the leaf link has at least four edges, the leaf cone folds onto
the intersection while fixing it. This gives a strong collapse to
any prescribed facet carried by the remaining cycles. If the link
is a triangle, the union strongly collapses to the leaf cone. The two local
cones each meet any prescribed facet in a conical subcomplex. On
adding that facet to either cone, fold its outside vertices to its
apex and then move the apex into the conical intersection. Both
folds fix the added facet. This allows arbitrarily many such leaf
blocks around a strongly collapsible central subcomplex. In
particular, a PL ball whose dual blocks have cycle rank at most
`d` has a categorical lower two-cover on its original face poset
if at most three of its blocks have rank `d`. The result also holds
if the minimal subtree joining those blocks has at most one of
them internally. These are paper deductions. The case of several
internal blocks with triangular leaf links remains open here.

Some trees with several internal blocks also admit the same folds.
For a triangular leaf link write the three link vertices as `a,x,y`,
so the other cone contains no edge `xy`. Add every separating facet
of the block to both colours. If the parent facet lies in the leaf
cone, both enlarged colours can fold to it. If all separators lie
in the other cone and the parent facet misses `y`, it suffices that
the separators containing `y` share a vertex of `R`. That vertex
dominates `y` in the enlarged leaf colour. Deleting `y` leaves a
cone at `a`, which folds to the parent facet. When each block admits
one of these choices, the relative folds compose toward the root.

The relative rigidity theorem checks the obstruction above directly
in Lean. The incident-maximal-face test only needs to be imposed at
the unpinned original vertices. Since each pinned vertex stays fixed
in every row, the test propagates fixity of every original vertex
through the chain. Lean verifies the five triangles, their shelling
intersection data, and impossibility of a chain into `124` fixing
its original vertices at any common ordinary depth.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Strong collapses and barycentric subdivision](https://arxiv.org/abs/0907.2954)

## Deleting the cofaces of exceptional edges

Let the complex be assembled by attaching pieces along full simplices
with at least three vertices. In each piece, suppose a main cone contains
every face that avoids the marked edges, and its apex is outside all
marked edges of that cone. Suppose each face of the whole complex contains
at most one marked edge. The retained part of each piece is a cone.
Each retained interface is a simplex or a simplex with the cofaces of
one edge removed. It has an apex because the interface has at least
three vertices.

For a new retained face, intersect it with the interface and use the
two apexes in succession to get a fence relative to the old part.
Peel the pieces in reverse order and contract the root cone. The region
of faces containing an edge contracts by using the unique marked edge
as a lower bound and joining the terminal constants in the ambient
face poset. Lean proves the resulting categorical lower two-cover
after two ordinary subdivisions.

In the eight-facet block with facets
`01234, 01235, 01356, 01247, 12356, 02347, 12346, 23467`, the exceptional
edge `17` occurs only in `01247`, and after its cofaces are removed the
block is a cone at `3`. In the chain construction, an inherited marked
edge enters the next block as `26` and cannot propagate further. This
gives arbitrarily long chains of stable category exactly two by the
paper argument. The upper bound uses the cone criterion, and the
lower bound comes from a retract onto an undominated core. The relative
obstruction at `23467` persists at every ordinary depth in the
internal blocks.

## A vertex colouring for arbitrary blocks of cycle rank at most the dimension

For a finite triangulated PL `d`-ball with `d ≥ 2`, assume every block of
its facet dual graph has cycle rank at most `d`. Then the face poset of
its first ordinary subdivision has a categorical lower two-cover. This
paper proof allows arbitrarily many internal rank-`d` blocks.

Root the block-cut tree and use the parent cut facet as the interface
of each new block. Connected vertex supports confine every vertex
shared with the old part to that facet. Blocks of rank less than `d`
have a common cone vertex. In a rank-`d` block, choose a spanning tree
of the overlap graph of a basis of link cycles. Among two leaves,
one can be removed while leaving the interface carried by the other
cycles. A facet exclusive to one leaf belongs to none of the other
basis cycles. The retained cycles generate a main cone containing
the interface.

If the removed link is long, the leaf cone folds into that main cone
relative to the interface. If the link is a triangle, all faces outside
the main cone contain its exceptional edge. That edge has an endpoint
outside the interface. Extend an existing vertex two-colouring across
a relative fold by pulling it back along the retraction. In the
triangular case, make the exceptional edge bichromatic. Both
monochromatic subcomplexes of that block then lie in the main cone.

Fix a colour. The monochromatic interface is a full simplex on its
vertices of that colour, or empty. In the first case a fence through the
main cone pushes each new monochromatic face into the monochromatic
interface and fixes all old monochromatic faces. In the second case
the new monochromatic faces are incomparable with the old ones and
their contractions can be performed separately. For a relative fold,
the endpoint preserves the colour by the choice of the colouring.
Induction gives categorical inclusions of the two monochromatic
subcomplexes in the ambient face poset.

A face meeting one colour maps down to its intersection with that
colour, so each of the two resulting upper sets is categorical. A
chain lies entirely in at least one of the upper sets, by considering
its minimum face. The chains contained in either upper set form a
categorical lower set of the first subdivision. The same proof works
for a connected compact triangulated PL manifold with vanishing first
mod-two homology and the same cycle-rank bound. Question 6.3 remains
open in general.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Strong collapses](https://arxiv.org/abs/0907.2954)

## A finite relative core for a block of bounded cycle rank

Let a biconnected dual block of a triangulated PL `d`-ball have cycle
rank `r ≥ 2`. Fix any one of its facets. The block strongly collapses
relative to that facet onto a pure induced subcomplex with at most
`d + 4r − 3` vertices and `5r − 3` facets. A rank-five block in
dimension four therefore reduces to at most 21 vertices and 22 facets.

Retain the prescribed facet and the facets of dual degree at least
three. The sum of the excess degrees over two is `2r − 2`, so at most
`2r − 1` dual vertices are selected. Each dual path between selected
facets whose interior has degree two is traversed by a link cycle.
Its endpoints share the `d − 1` vertices of that cycle's centre.
Ordering the selected facets along a spanning tree of these paths
bounds their vertex union by `d + 1 + 2(2r − 2)`. Each vertex outside
this union occurs only on one path, by connected supports. A vertex
of the link centre dominates it and belongs to the retained union.
Deleting the dominated vertices gives the induced subcomplex.

On a path with at least three dual edges, the surviving vertices of
its simplicial link segment belong to the two end facets. Every
surviving link edge is in one of those facets. A path with two dual
edges can contribute one internal facet. Suppression of degree-two
vertices preserves cycle rank, so there are at most `3r − 2` such
paths, including direct edges. This gives the facet bound. Lean
checks the extension of the colouring and the resulting cover
under the local fold and exceptional-edge hypotheses. The
relative retraction transports the two-colour problem on a prescribed
interface in both directions. The finite-core reduction is a paper
argument and leaves the rank-five local colouring question open.

## A one-subdivision two-cover up to dual-block rank five

Let `K` be a finite triangulated PL four-ball. If every block of
its facet dual graph has cycle rank at most five, the face poset of
its first ordinary barycentric subdivision has a categorical lower
two-cover. There may be arbitrarily many internal rank-five blocks.
The rank-five proof gives the same local extension of arbitrary
binary labels on an entering facet that is used in the block-cut
tree construction above.

For a rank-five block choose a link-cycle basis. If a vertex occurs
in at least four centres, all the corresponding cycles generate a
cone `M`. A remaining cycle generates a link cone `C`, with the
two-facet intersection from the rank-four argument. When the
entering facet is in `M`, the earlier relative fold or exceptional
edge applies. When it is in `C`, first fold the private vertices
of `M` to its apex, fixing `C`. The resulting part of `M` lies
on the vertices of the two common facets. If its faces do not
all lie in `C`, each extra face contains the edge joining the two
link neighbours of the apex of `M`. That edge is absent from
`C`, and making it bichromatic gives the local extension.
Pull the colours back along the preliminary folds.

If the overlap graph has a vertex of degree at least three, extend
three edges at it to a spanning tree. The distances from that root
to the other four cycles sum to at most five. A tree edge loses at
most one vertex of a centre, so some vertex of the root's
three-vertex centre is omitted at most once. This leaves a path
or a pentagon as the overlap graph when no four centres have a
common vertex.

For a path, separate the cycles into two adjacent intervals of
lengths two and three. Each interval generates a cone. Adding a
cycle in path order contributes one to the cycle rank plus the
number of extra shared dual vertices outside the unique shared
edge. Equality of the total rank with five excludes those extra
contacts. The two cones meet in the subcomplex generated by the
two incident facets of the separating ridge. Write the ridge as
`rho` and the extra vertices of its two facets as `x,y`.
Choose the first cone to contain the entering facet `G`.
Make `x,y` bichromatic if possible. If both are already pinned
to the same colour on `G`, their edge belongs to the first cone
and is absent from the second. Give a free vertex of `rho` that
colour. Such a vertex exists because `G` has five vertices and
`rho` has four. The two monochromatic traces are cones or empty,
and each trace is full on its vertices in the second monochromatic
region. The ambient cone fences send that second region into the
trace while fixing the first. An empty trace gives two independent
contractions.

For a pentagon with no fourfold centre vertex, the five centres
are the complements of the edges of a pentagon on a five-vertex
set `S`. The five tetrahedra `S−v` are interior ridges with
dual edges in the block. Their sum over the field of two elements
bounds a 4-chain. The chain has one dual component, since any
nonempty cycle on those five tetrahedra uses all five. Any component
outside the block would attach to a single facet. Its boundary
would be zero or the boundary of that facet, giving a nonzero
4-cycle in the ball in either case. Thus the filling chain lies
inside the block. If it has `v` facets, it has `(5v−5)/2`
internal dual edges and cycle rank `(3v−3)/2 ≤ 5`. The integer
`v` is one or three. Three facets cannot have five dual edges,
so `S` itself is a facet.

Write `F_v = (S−v) ∪ {w_v}` for the other facet across ridge
`S−v`. Each link cycle gives an outer path between two such
facets. Equality among the `w_v` can occur only on adjacent
pentagon labels and forms a matching. In the relative core, a
two-edge outer path omitting labels `u,v` contributes the facet
`(S−{u,v}) ∪ {w_u,w_v}`. A longer path contributes no additional
facet unless it contains the entering facet. In that case keep
the entering facet and reduce the two portions of the path
separately. Every additional retained facet on that path contains
`S−{u,v}`.

For a supporting vertex `p` in `S`, give `w_p` the opposite
colour. A face of that colour in the spoke facet omitting `p`
can then extend by `p` inside `S`. A face in a connector
omitting `p,q` extends by `p` inside `F_q`. Choose the two
supporting vertices with distinct spoke values, one of them free
of the prescribed labels. When the entering facet is inside a
long path, choose both supporting vertices in `S−{u,v}`.
There are at least two distinct spoke values there, and the
entering facet pins at most one. Otherwise there are at least
three choices of spoke value, with at most two pinned. Give the
free value the opposite colour of the other. This produces the
two required ambient cone contractions, and the relative
retraction from the original block pulls them back.

Rooted gluing and the chain-minimum argument then give the claimed
one-subdivision lower cover. The topological classification of
rank-five blocks is a paper proof. The unrestricted Question 6.3
remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) ·
[Barmak and Minian](https://arxiv.org/abs/0907.2954)

## Local constraints on overlapping dual link cycles

Let a connected dual block have a binary cycle basis of simple link
cycles. Assume the cycles cover its edges and their edge-overlap
graph is connected. For every dual edge \(e\), choose a tree \(T_e\)
on the basis cycles that use \(e\). Let \(H\) be the multigraph on
the basis cycles whose edges are the union of these trees, labelled
by their dual edges. For a dual vertex \(f\), use the subgraph
\(H_f\) on cycles through \(f\) with the tree edges labelled by
dual edges incident to \(f\).

Each \(H_f\) is connected. The binary cycle spaces of the \(H_f\)
map isomorphically by summation onto that of \(H\). To see
injectivity, take local even edge sets summing to zero. For each
dual edge \(e\), both endpoint sets select the same subset of
\(T_e\). For each index \(i\), collect the dual edges whose
selected subset has odd degree at \(i\). This is an even edge set
supported on the \(i\)-th simple cycle, so it is empty or the
whole cycle. Their sum vanishes by the parity of the number of
odd-degree vertices in each tree subset. Independence of the
basis forces all those even edge sets to be empty. The selected
subsets of the trees are then even and must be empty as well.

Let \(k_f\) and \(k_e\) count cycle occurrences at a dual vertex
and edge. Counting vertices and edges in the separate cycles gives
\(\sum_f k_f=\sum_e k_e\). If the basis has size \(r\), this gives
\(r=1+\sum_f(k_f-1)-\sum_e(k_e-1)\). The graph \(H\) is
connected and has \(\sum_e(k_e-1)\) edges, each counted in two
local graphs. Writing \(c_f\) for the component count of \(H_f\)
gives \(\sum_f\beta_1(H_f)=\beta_1(H)+\sum_f(c_f-1)\).
Injectivity now forces connectivity of every local graph and
surjectivity of the sum map.

The connectivity part also follows by splitting \(f\) into these
components. The split graph is connected, has the same edges, and
each basis cycle lifts with its original edge support. Lean proves
that any such edge-bijective connected splitting is trivial when
the binary cycle basis lifts. The split graph construction from PL
block data and the direct-sum calculation above are paper arguments.

If the overlap graph in dimension four is unicyclic with circuit
length at least four, three cycles cannot share a dual edge, so
\(H\) is the overlap graph itself. Its sole circuit lies in one
\(H_f\). Each pair of distinct interior triangle centres can share
only one dual edge, and every circuit edge marks a distinct ridge
of \(f\). There are at most five such ridges. This rules out a
hexagonal circuit, including one with attached trees. For a
pentagonal circuit it forces a common facet, with the centres
obtained by deleting the two missing vertices of successive
ridges.

There is also a constraint on separating the basis into two groups
with connected graph unions \(Q_A,Q_B\). Their cycle spaces
span the cycle space of the union, since together they contain
the full basis. Their cycle spaces intersect in the cycle space
of the common graph \(J\). Thus
\(\beta_1(Q)=\beta_1(Q_A)+\beta_1(Q_B)-\beta_1(J)\).
Counting vertices and edges of the union gives this same
expression plus the number of components of \(J\) minus one.
Consequently \(J\) is connected. If \(J\) has just one or two
edges, it is a path. Connected facet supports then identify
the intersection of the simplicial subcomplexes with the
subcomplex generated by the common facets. Indeed every dual
edge belongs to a basis cycle, so an edge cannot join facets
exclusive to opposite groups.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## A one-subdivision two-cover with tree overlap at rank six

Let \(K\) be a finite triangulated PL four-ball whose facet-dual
blocks have cycle rank at most six. Suppose each rank-six block
admits a basis of interior triangle link cycles for which the graph
\(H\) above is a tree. This includes every basis whose edge-overlap
graph is a tree, as well as some with several cycles sharing one
ridge. Then the face poset of the first ordinary
barycentric subdivision has a categorical lower cover of size two.

For a rank-six block, if a vertex lies in at least five centres,
the established cone argument with one exceptional cycle applies.
Otherwise choose a centroid of \(H\) and let \(R\) be
its three-vertex centre. Every vertex of \(R\) is absent from at
least two of the other centres. A three-cycle branch gives a cut
into two connected triples. Each triple has a common centre
vertex, as an overlap step can remove at most one vertex of a
centre. The two groups therefore generate cones.

In the remaining tree shapes all centroid branches have size one
or two. A single branch omits one vertex of \(R\). A double
branch omits its first missing vertex at the near centre and
can have at most three omissions altogether. With three
omissions, it loses that same vertex twice and one more vertex
at the far centre. If all branches are single there are five
omissions, fewer than the minimum of six. If just one branch is
double there are at most six omissions, so its twice-omitted
vertex is present everywhere else.

With two double branches and one single branch, there are at
most seven omissions. If either double branch has fewer than
three omissions, all three vertices are omitted exactly twice
and the other double branch supplies a vertex omitted only
there. If both have three omissions, their twice-omitted
vertices must differ, since otherwise there are too few omissions
left for the other two vertices. The third vertex must take at
least two of the remaining three omissions, leaving at least one
of the two twice-omitted vertices present outside its own branch.
Cut off the double branch that omits this vertex. Its two centres
overlap, and the other four have the chosen common vertex, so
both parts generate cones.

Each cut crosses one edge of \(H\). A shared dual ridge has cycles
in both groups, so its tree \(T_e\) crosses the cut. Only the label
of the cut edge can occur this way. The common dual graph is
connected and has just one edge. The simplicial intersection
is therefore precisely the two incident facets and their faces.
The relative two-cone extension handles any prescribed facet
and its binary colouring. Rooted gluing then gives the stated
cover. The rank-six tree analysis is a paper proof and the
two-cone extension and subdivision transfer are checked in Lean.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

The same relative extension holds at rank six when the labelled
overlap graph is unicyclic with a triangular circuit. The three
circuit labels are distinct. Two identical labels would put all
three centres on one ridge, precluding a second shared ridge
for the remaining pair. The local cycle-space decomposition puts
the circuit in a single facet. Its three centres are pairwise
intersections of the three circuit ridges there, so they have
two common vertices.

If a pendant branch contains the other three centres, cut it
off as a cone opposite the triangular core. If the branches
have sizes two and one, cut off the size-two branch. The core
and the remaining singleton still share one of the core's two
common vertices. In both cases the interface is the two facets
of the cut ridge. If there are three singleton branches, each
omits at most one of the two common vertices. One vertex
therefore belongs to at least five centres. The one-exceptional-
cycle extension applies.

## A one-subdivision two-cover with any one rank-six root block

Let \(K\) be a finite triangulated PL four-ball whose facet-dual
blocks have cycle rank at most six. Suppose each rank-six block
except possibly one \(Q\) has a basis with tree overlap or with one
triangular circuit in the labelled overlap graph, or contains
the full dual star of an interior edge. The overlap graph of
\(Q\) is arbitrary. Then
\(\operatorname{cat}(F(\operatorname{sd} K))\le 2\).

If five centres in a basis of \(Q\) share a vertex, the
one-exceptional-cycle argument gives the required relative
extension at \(Q\). Otherwise take any spanning tree of its
edge-overlap graph. The centroid argument above uses only
the chosen tree and the centre vertex occurrences to split
the six cycles into two groups with a common vertex in each
group. Their facet unions are two cones covering \(Q\).
Every facet belongs to at least one cone.

Root the block-cut tree at \(Q\). Each component attached to
this root meets the root and the previously attached components
in its entering facet \(G\). Connected facet supports give
this intersection, since a shared face must pass through the
entering facet. Seed all vertices of \(G\) with the colour
of a root cone containing \(G\). Extend the colouring within
that component using the relative extension at each block.
Different components may use different labels for a shared
root vertex.

For the colour of \(G\), the monochromatic face poset of the
component has an ambient fence into \(F(G)\) fixing it. Compose
the local fences in reverse attachment order. A nonempty
trace permits the fence to extend by the identity on the
preceding region. An empty trace gives disjoint lower regions
with no mixed comparisons. Contract the new region and move
its constant to a point of the preceding region along an
ambient comparability path. The other colour is categorical
by the same argument, starting a new categorical region
whenever the preceding one is empty.

For each colour, first restrict a face meeting that colour
to its monochromatic part. This is a row below the inclusion.
For the chosen colour it fixes \(F(G)\). Lift the resulting
fences to nonempty chains, preserving fixed chains of points
fixed by the original fence. The two chain domains consist
of chains all of whose faces meet their respective colours.
They are lower sets and cover the component, by looking at
the least face of each chain. The chosen colour has a relative
fence into the full chain region of \(G\). The other colour
has a categorical fence and avoids that region.

In the root, use the chain regions of the two cones as the
two categorical lower sets. For each attached component, glue
the relative fence of its chosen colour by the identity on
the existing set of that colour, which contains the full
chain region of \(G\). Its other colour is disjoint from the
existing set of that colour, so their categorical contractions
combine in the connected ambient chain poset. The resulting
two lower sets cover \(F(\operatorname{sd} K)\).

The relative and disjoint lower-region pasting step is checked in
Lean as `RootConeColour.categorical_colours_union_of_relative_branch`.

### Monochromatic root colourings

For triangle-free edge overlap or a full interior edge star,
one can also give the root a binary vertex colouring with
categorical monochromatic face posets. This stronger local
property permits the original global colouring argument.

One sufficient root condition is that \(Q=A\cup B\) is a union
of two cones, and all their common vertices lie in the union
of one face of \(A\) and one face of \(B\). Give the private
vertices of each cone its own colour. Give each shared vertex
a colour according to a chosen face that contains it. A face
of the first colour in \(B\) then lies in the chosen face of
\(A\), and symmetrically for the second colour. Lean checks
this criterion in \(\texttt{RootConeColour}\).

### Triangle-free edge overlap

At a facet \(F\), form the graph on the incident dual ridges,
joining the two used by each basis cycle through \(F\).
This graph is connected by local overlap connectivity. It is
simple since its edges correspond to distinct triangle centres,
and has degree at most two because three cycles on one ridge
would give a triangle in the overlap graph. Every cyclic local
graph is therefore a square or a pentagon. If \(t\) facets
have cyclic local graphs, the direct-sum formula above gives
overlap rank \(t\). Indeed the local overlap graph at a facet
is the line graph of the local path or cycle.

Two different cyclic facets share at most two centres. Three
shared centres would lie in their common ridge and give a
triangle. Thus with six centres any two local circuits must
be squares with exactly two common centres. These centres use
the common ridge and supply one common overlap edge. The two
pairs of omitted centres are disjoint. At most three local
circuits can occur, and three would have nine distinct edges,
whereas rank three on six vertices has eight. The overlap graph
is therefore a tree, a single square or pentagon with trees
attached, or two squares sharing one edge.

The tree case was handled above. At a square, the four centres
share one vertex of the central facet. If the two remaining
cycles form a pendant path, cut it off along its attaching
ridge to obtain two cones with a two-facet intersection. For
two leaves, absorb those containing the central apex into the
main cone. Every remaining leaf meets the rest in the two
facets of its attaching ridge. Its long link circle folds
onto these two facets by deleting private vertices. A triangular
link contributes one exceptional edge, contained in every
new face outside the main cone. At most two exceptional edges
remain, so colour their endpoints differently in both cases.
Both colour regions then lie in the main cone.

At a pentagon, the remaining cycle attaches to an outer path
of the pentagonal piece, since its attaching ridge cannot
be a spoke shared by two other cycles. A long link of the
attached cycle folds to its two common facets. For a triangular
link let \(xy\) be its exceptional edge. Keep the entire
attachment path when folding the other paths to the pentagonal
core. Private vertices on those other paths cannot appear on
the attached cycle, by connected facet supports and the exact
two-facet interface. The three vertices of the retained path
centre include two with distinct spoke labels, since repeated
labels form a matching. Choose these as the two supporting
vertices and give their spoke labels opposite colours. The
edge \(xy\) can also be made bichromatic. If both endpoints
already have prescribed colours, those colours differ.
Every retained path facet contains both supports. On all
other facets the pentagonal support proof still applies.
The attached cycle adds no monochromatic face off the
pentagonal piece.

For two squares sharing an edge, label the common ridge
\(abcd\), with incident facets \(abcdx,abcdy\). The common
centres are \(bcd,acd\). In each of these two facets the square
of deleted pairs uses \(a,b\), the respective off-ridge
vertex, and one of \(c,d\). If both use the same one, the
other belongs to all six centres. Otherwise the remaining
centres are \(bdx,adx,bcy,acy\) after interchanging \(c,d\)
if needed. Group by \(b\) and \(a\) to obtain two cones.
Their shared dual graph is the path on the three common
ridges \(abdx,abcd,abcy\). Hence their simplicial intersection
is generated by four facets \(abdxz,abcdx,abcdy,abcyw\).
The two terminal facets cover every shared vertex, so the
root criterion applies, including when some off-ridge vertex
labels coincide.

### A full interior edge star

If the link of the interior edge \(uv\) has \(m\) vertices,
its dual graph has cycle rank \(m-1\). The triangle link
cycles with centres \(uvx\), indexed by the link vertices,
have only their total-sum relation. Every dual link edge
occurs for the two ends of one link edge and the link
one-skeleton is connected. Choose \(m-1\) cycles and extend
to a basis of the block. For \(m\ge 6\) at least five
centres have a common vertex. For \(m=5\), one further
centre shares a ridge with one of the four chosen centres
and must contain \(u\) or \(v\). Again five centres share
a vertex, so the one-exceptional-cycle result applies.

For \(m=4\), three selected cycles span the dual graph of
the edge star \(X\). An extra cycle cannot have both \(u,v\)
in its centre, since it would belong to that span. Unless
the five-centre result already applies, at most one extra
cycle contains \(u\) in its centre and at most one contains
\(v\). Such a cycle shares at most one ridge with \(X\),
corresponding to its link vertex at the other endpoint.
A cycle with neither endpoint in its centre shares no
edge with \(X\). Moreover, if two extra cycles of opposite
endpoint types overlap, their common ridge contains both
endpoints and is their common tie to \(X\).

If only one of the three extra cycles shares an edge with
\(X\), the three extra cycles are connected and generate
a cone. Their interface with the conical \(X\) consists
of the two facets of the single tie. Otherwise the extra
cycles are \(U,V,O\), with the first two attaching to
\(X\) at \(u,v\) respectively and the third containing
neither endpoint. If \(O\) overlaps only one of \(U,V\),
put it with that cycle and take \(X\) and the other cycle
as the other cone. The interface again has one shared ridge.
If \(O\) overlaps both, put all three extra cycles in one
group \(Y\). Their two overlapping pairs of centres share
a vertex of the centre of \(O\), so \(Y\) is a cone.
The common dual edges of \(X,Y\) are precisely the two
ties of \(U,V\) to \(X\). If those ties coincide, the
established two-facet interface applies. If they differ,
the common graph is a three-facet path entirely inside
the tetrahedral edge star \(X\).

In the latter case write its middle facet as \(S=uvabc\),
with \(d\) the fourth tetrahedral link vertex. The two
end facets are \((S\setminus\{p\})\cup\{d\}\) and
\((S\setminus\{q\})\cup\{d\}\) with distinct \(p,q\) in
\(\{a,b,c\}\). The interface has vertex set \(S\cup\{d\}\)
and just one minimal missing face \(T=\{p,q,d\}\). This
triple is a face of the fourth facet of \(X\) and is
absent in \(Y\) by the exact interface.

For a prescribed facet \(G\) in \(Y\), make \(T\)
bichromatic by choosing the colour of a free vertex.
Such a vertex exists because \(T\) is absent from \(Y\).
Then every monochromatic face of \(X\) lies in the common
interface, and both colour regions contract in the cone
\(Y\) relative to their traces on \(G\).

For a prescribed facet \(G\) in \(X\), extend its colours
arbitrarily. Every face \(s\) of \(Y\) restricts on
the common vertex set to a face of the interface or to
the empty set, because \(T\) is absent from \(Y\). Let
\(b\) be an apex of \(Y\), which is in every common
facet. On new monochromatic faces use the ambient rows
\(s\subseteq s\cup\{b\}\supseteq(s\cap(S\cup\{d\}))\cup\{b\}\).
Keep old monochromatic faces of \(X\) fixed. Each old
face below a new one lies in the shared vertex set and
thus below all rows. The final row lands in the full
face poset of \(X\). In that cone, contract to the
prescribed colour trace of \(G\), fixing it, or contract
categorically when the trace is empty. This yields the
full relative extension for an interior-edge block in
any position.

These are paper reductions from the PL block geometry to
the local Lean constructions. The arguments for the new
cyclic cases use freedom to choose the root colours. Mac Lane's
1937 planarity criterion explains why a binary cycle basis using
each edge at most twice forces the underlying graph to be planar.
The local ridge graphs here control the actual shared simplices.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## The sharp rank bound for two cones in one dual block

Let \(K\) be a finite triangulated PL \(d\)-ball, where \(d\ge2\).
Every facet-dual block of cycle rank at most \(2(d-1)\) is the
union of two cone subcomplexes. This bound is sharp in every such
dimension, even for a ball with one dual block and a path of
link-cycle overlaps.

To prove the bound, put \(k=d-1\) and choose a spanning tree of
the edge-overlap graph of a basis of link cycles. The centre of
each cycle has \(k\) vertices. Across a tree edge the centre
changes by one vertex. Any connected group of at most \(k\)
cycles has a common vertex, because at most \(k-1\) centre
vertices can be lost in a root-first traversal.

Let \(c\) be a centroid of the tree. Every branch at \(c\) has
at most \(k\) nodes. If some branch has exactly \(k\), cutting
it off gives two connected groups of size at most \(k\).
Otherwise consider the vertices of the centre of \(c\) that
are omitted in each branch. An omitted vertex has a first edge
on a path from \(c\) at which it disappears. Each edge accounts
for at most one distinct first omission. The number of distinct
omissions in a branch is therefore at most its size. The sum
of those numbers is at most \(r-1<2k\), where \(r\) is the
basis size. A vertex of the centre of \(c\) is omitted in at
most one branch. If there is such a branch, cut it off. It
has a common centre vertex by its size, and the complementary
group has the chosen vertex. If there are no omissions of the
chosen vertex, the block is a cone. Lean checks the selection
from the branch omission sets in \(\texttt{CentroidOmission}\).

The absolute covering bound is also a consequence of the
partiteness of tight uniform trees. Unfold repeated labels along
the tree, giving each newly introduced local vertex a fresh copy.
This makes a tight \(k\)-tree on \(k+r-1\) vertices. Its smallest
part has size at most two and hits every centre after projecting
the copies back. The centroid proof provides the connected cut
used below.
[Füredi, Jiang, Kostochka, Mubayi and Verstraëte](https://doi.org/10.1137/17m1160926)

If the labelled overlap graph itself is a tree, use it for the
cut. Every common dual ridge between the two sides labels a tree
edge crossing the cut. There is just one such shared dual edge.
The connected-interface lemma makes the common subcomplex exactly
the union of its two incident facets. A prescribed facet has
\(d+1\) vertices, fewer than the \(d+2\) vertices of the
interface. The dimension-independent relative two-cone extension
therefore applies. As a consequence, one arbitrary block of
rank at most \(2(d-1)\) may serve as the root of a one-subdivision
categorical two-cover when the other blocks satisfy the relative
extension criterion. In particular they may have labelled overlap
trees of rank up to the same bound.

For sharpness, start with the join of a \(k\)-vertex simplex
with a pentagon. This is a PL \(d\)-ball with a central
codimension-two face. Order its \(k\) centre vertices and
retain a spare link vertex \(q\). At each step replace the
oldest centre vertex \(p\) with the spare vertex \(q\).
Write \(P\) for the old centre and \(P'=(P\setminus\{p\})\cup\{q\}\).
The spare occurs in exactly two old facets, \(P\cup\{q,x\}\)
and \(P\cup\{q,y\}\). Attach the join of \(P'\) with the
three-edge path \(x,z_1,z_2,y\), with \(z_1,z_2\) fresh.
The intersection consists of the two boundary ridges
\(P'\cup\{x\}\) and \(P'\cup\{y\}\), and their faces. They
form a PL \((d-1)\)-ball, so the attachment preserves the
PL ball property. The new centre has pentagonal link, and
\(z_1\) serves as the next spare. Earlier centres are interior
and cannot lie in the boundary disk of attachment. Their
complete links persist.

The dual graph gains three vertices and four edges on an
ear between the two old facets, preserving biconnectivity
and increasing rank by one. Each new link cycle shares just
the old edge at the spare vertex. That edge belongs to the
preceding cycle alone. The new cycles are independent by
their new edges, so the overlap graph of the resulting basis
is a path. After \(2k\) replacements the rank is \(2k+1\).
The first, \((k+1)\)-st and final centres are pairwise disjoint
because they are consecutive disjoint length-\(k\) windows
in the ordered list of all introduced centre vertices.

Any pair of vertices misses one of these centres. Within its
star the pair would have to hit every pentagon edge in the
link to hit every facet. A pentagon requires three vertices for
an edge transversal. Hence no two apices can hit every facet,
which rules out a cover by two cone subcomplexes. This is a
bound on cone covers in the original triangulation. The proof
of the PL realization and the conversion from ranks to the
Lean omission hypotheses are paper arguments.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Choosing a receiving cone for each colour

Let \(A\) and \(B\) be cones covering a facet-dual block. Assume their
intersection is generated by full facets and write \(W\) for the shared
vertex set. Both cone apices belong to every common facet. For a
prescribed facet \(G\), write \(G_i\) for its trace of colour \(i\).
A colour can be received by \(A\) if every monochromatic face of
\(B\) whose vertices lie in \(W\) belongs to \(A\), and its nonempty
\(G_i\) is a face of \(A\). The same rule with the cones exchanged
allows the colours to choose different receiving cones.

For a face \(s\) outside the receiving cone, with \(b\) the apex of
\(B\), use the two order comparisons
\[
  s\ \subseteq\ s\cup\{b\}\ \supseteq\ (s\cap W)\cup\{b\}.
\]
Keep the faces of \(A\) fixed. Any fixed face below an altered one
lies in the shared vertex set and thus below every row. The intersection
is a cone at \(b\), so both rows are ambient faces and the endpoint is
in \(A\). Contract in \(A\), fixing the nonempty trace on \(G\) if
present. Conversely, a monochromatic \(B\)-face on \(W\) absent from
\(A\) obstructs even a monotone endpoint into \(A\) that fixes the
old monochromatic faces. Its singleton subfaces are fixed, so its
image would have to contain the entire missing face. The two directions
of this argument are checked in `ConeTraceColour` with the incidence
of the traced faces supplied as a hypothesis.

Suppose the intersection is generated by \(S\), \(S-p+x\), and
\(S-q+y\), where \(p,q\) are distinct vertices of \(S\) and \(x,y\)
are outside \(S\). When \(x=y\) the unique minimal missing face on
\(W\) is \(\{p,q,x\}\). For any entering facet \(G\) in \(A\), if
that triple occurs in \(B\) it is absent from \(A\), so one vertex
is free on \(G\). Colour that vertex so the triple is bichromatic.
Both colours can then be received by \(A\). This extends arbitrary
prescribed colours at each such block in the rooted gluing theorem.

For distinct \(x,y\), the missing edges on \(W\) are \(px,xy,yq\).
Let \(E_A,E_B\) be the disjoint sets of those edges present in the
respective cones. A colour can be received by \(A\) when it is absent
as a monochromatic colour on \(E_B\). It can be received by \(B\)
when it occurs on no edge of \(E_A\) monochromatically and its trace
on \(G\) uses only vertices of \(W\). These conditions give an extension
for every seed when \(G\subseteq W\), and for every monochromatic
seed on any \(G\).

Indeed, if the seed extends to a proper two-colouring of \(E_B\),
both colours use \(A\). Every edge of \(E_B\) has a free endpoint.
A parity conflict can only occur in a component of length two or
three, with two vertices prescribed at incompatible colours. For a
length-two component, putting the middle vertex in the colour of either
prescribed endpoint chooses the colour of the unique monochromatic
edge. If the third edge lies in \(A\), its forced monochromatic label,
if any, excludes at most one of these choices. For the full path of
length three there is no edge in \(E_A\). A distance-two conflict is
handled as before, and in a distance-three conflict the endpoint
colours agree. Put the monochromatic edge at an end for the endpoint
colour or in the middle for the opposite colour. Thus when
\(G\subseteq W\) a suitable second receiving cone always exists. The
same choice works when the vertices of \(G\) outside \(W\) use at most
one colour and \(G\cap W\) is empty or a face of the intersection.
In that case the third edge cannot be forced monochromatic on the gate,
and the chosen colour can avoid every private gate vertex. For a
monochromatic seed the distance-two conflict cannot occur, and at
distance three the opposite colour has empty gate trace.

### Relative extension for a square with two leaf cycles

In the triangle-free square case, let the four core cycles generate
\(M\) and let the leaf cones be \(L_1,L_2\). The exact interface
of each leaf with the rest consists of the two core facets of its
attaching ridge. It follows that every face common to the leaves
lies in \(M\). The block admits a relative extension of every
binary seed on every entering facet. Therefore these blocks
can occur repeatedly in the block-cut gluing theorem.

For a gate in \(M\), fold the private vertices of the long leaf
relative to the core and the other leaf. The remaining two cones
have the established two-facet relative extension. For a gate
in \(L_1\), a long link in \(L_2\) can be handled in the same way.
Suppose instead that \(L_2\) has triangular link. Its new faces
contain the exceptional edge \(uv\), which is absent from
\(M\cup L_1\). Making \(uv\) bichromatic lets \(L_2\) retract into
\(M\cup L_1\) on each colour: map its private vertices to its
apex, giving them the apex's colour. The image of every new
monochromatic face lies on the shared vertices and hence in \(M\).
Each such face and its image lie in a common face by conicality.

To receive both colours of \(M\) in \(L_1\), there is at most
one further edge \(xy\) to make bichromatic. This is the only
possible missing trace, between the two off-ridge vertices of
the \(L_1\) interface. If it is active, it is present in \(M\)
and absent from \(L_1\). It differs from \(uv\). If the two edges
share a vertex and the other endpoint of \(uv\) belongs to
\(L_1\), that endpoint belongs to the shared vertex set of \(M\)
and \(L_1\). It must lie in the attaching ridge, because the
only other possibilities are \(x,y\). The edge \(uv\) would then
occur in a common facet, a contradiction. So one endpoint of
the two-edge path is free on the gate. Neither edge has two
prescribed endpoints. Proper binary colours on both edges
therefore extend the gate labels. The relative fences through
\(M\cup L_1\) now compose with the relative contraction into
the prescribed traces on \(G\). This is a paper application of
the receiving-cone fence and the earlier relative fold.

It remains to consider a gate in \(M\) with both leaves triangular.
A leaf whose centre contains the apex of \(M\) can be absorbed into
\(M\), leaving a two-facet attachment. Otherwise each leaf adds one
exceptional edge. Both can be made bichromatic unless they have
one common endpoint \(t\) and their other endpoints \(x,y\) in the
gate are prescribed different colours. Then \(t\) is free. The
following argument permits one of the two exceptional edges to
be monochromatic.

Write the central facet as \(S=\{a,0,1,2,3\}\), with \(a\) the
core apex and the other indices in cyclic order. Successive
indices \(i,j\) have link centre \(T_{ij}=S\setminus\{i,j\}\).
The facet across \(S-i\) is \(F_i=(S-i)\cup\{w_i\}\). Local
overlap connectivity at each facet shows that different core
cycles meet only at \(S\) and the corresponding \(F_i\). At a
common facet away from these, a shared edge incident there would
be needed to connect the participating cycles. The core dual
graph is thus the four spokes and the four outer paths. The
link sequence on the outer path \(P_{ij}\) from \(F_i\) to
\(F_j\) has the form \(j,w_i,\ldots,w_j,i\).

A vertex occurring strictly between the end spoke labels on a
path is private to that path. Its connected facet support in the
block cannot leave through either endpoint. Excursions through
leaves can be replaced by the shared edge between their two
interface facets, so support in the core remains connected. If
\(w_i=w_j\) for distinct indices, the spoke facets share a ridge.
This edge must be in the core graph, since a leaf shares only its
attaching edge and its endpoints with the core. Thus the indices
are consecutive, this label occurs at exactly two spokes, and
\(P_{ij}\) is a direct edge. At an outer-path link vertex \(z\)
with neighbours \(p,q\), the exceptional leaf has centre
\((T_{ij}-a)\cup\{z\}\) and exceptional edge \(pq\). It cannot
attach at a spoke ridge used by two core cycles.

If \(t\) is private to one path, choose a vertex \(k\) of its
centre other than \(a\). If \(t=w_i\) occurs at just one spoke,
choose the square index \(k\) opposite \(i\). In both cases
\(k\) lies in every core facet containing \(t\) and in the centre
of either leaf with \(t\) in its exceptional edge. Give \(t\) the
colour of \(x\). In the monochromatic region of that colour,
replace \(t\) by \(k\). The original face, the union with its
image and the image form an order fence. The image of a new leaf
face loses the exceptional edge and lies in \(M\). The fence fixes
the gate because \(t\) is free. The other colour already lies in
\(M\), so the core cone contracts both resulting regions relative
to their gate traces.

If \(t=w_i=w_j\) is repeated, let \(h\) be the other neighbour
of \(i\) and \(k\) the other neighbour of \(j\). The two exceptional
edges must arise on \(P_{hi},P_{jk}\), since \(P_{ij}\) is a direct
edge. Their initial link sequences from the repeated spoke are
\(h,t,z_1,x\) and \(k,t,z_2,y\). Both \(z_1,z_2\) are private to
their own paths. If \(z_1=w_h\), then \(x=i\) and the exceptional
edge lies in \(F_j\). The argument for \(z_2\) exchanges the roles.
The gate cannot contain both private vertices. Exchange the leaves
if needed so that \(z_2\) is free. Give \(t\) the colour of \(x\)
and \(z_2\) the colour of \(y\). The only core facet containing
\(t\) and lacking \(k\) is the next rim facet from \(F_j\) on
\(P_{jk}\). Deleting \(z_2\) from it leaves a face of \(F_j\).
Hence every face in the colour of \(t\) containing \(t\) again
extends by \(k\), also in the first leaf whose centre contains
\(k\). The other leaf adds no monochromatic face outside \(M\).
Use the same vertex replacement.

Finally, if \(t\in S\), it is one of the square indices \(i\).
The exceptions lie on the two paths \(P_{ij},P_{ih}\) incident
to \(i\), with \(k\) opposite \(i\). Each of their other endpoints
is private to its own path or equals \(w_i\). Two path-private
vertices cannot lie together in the gate, and the edges are
distinct. Thus, after exchanging the leaves, \(x\) is private to
\(P_{ij}\) and \(y=w_i\). The label \(w_i\) occurs at a single
spoke, since any other spoke carrying it would contain the missing
edge \(iw_i\). Cofaciality of \(x,w_i\) gives the link sequence
\(j,w_i,x,w_j,i\) and \(G=T_{ij}\cup\{w_i,x\}\). Give \(i\) the
colour of \(w_i\), and give \(w_j\) and every private link vertex
of \(P_{jk}\) the opposite colour, which is the colour of \(x\).
These assignments preserve the gate. The edge \(ix\) is now
bichromatic. The other leaf's centre contains \(j\). Every
core face in the colour of \(w_i\) extends by \(j\). On \(F_j\)
no outside label of this colour remains, so use \(S\). On inner
facets of \(P_{ij},P_{jk}\) the only possible outside labels of
this colour are \(w_i,w_k\) respectively, and extension takes
place in \(F_i,F_k\) respectively or in \(S\). Thus \(j\) supplies
an ambient cone contraction of the colour of \(w_i\) relative
to its gate trace. The other colour uses the core apex \(a\).

The square classification and these colour choices are paper
applications of the ambient fence and the two-facet extension.

### A rank-six obstruction for a prescribed two-cone cut

Join the triangulated disk on \(cqx,cpq,cpy\) with the edge \(ab\).
The resulting PL four-ball has facets \(abcpq,abcpy,abcqx\).
Adjoin \(bcpqx,bcpxy,bpqxw,bpxyw\) in that order. The intersections
with the preceding ball are generated by the boundary ridges
\(bcpq,bcqx\), then \(bcpx,bcpy\), then \(bpqx\), then \(bpxw,bpxy\).
The initial and added facets generate a cone at \(b\).

Adjoin \(acpyu,acpqu,acqxu,apytu,apqtu\) in that order. Their
intersections with the preceding ball are generated respectively
by the boundary ridges \(acpy\), \(acpu\) and \(acpq\),
\(acqu\) and \(acqx\), \(apyu\), and \(aput\) and \(apqu\).
At each two-ridge attachment the two ridges meet in a triangle.
Each attachment is a PL-ball gluing. These last five facets and
the initial three generate a cone at \(a\). Its intersection
with the cone at \(b\) is generated by the three initial facets.

The dual graph has twelve vertices and seventeen edges. The six
triangle link cycles centred at \(acp,acq,apu,bcp,bcq,bpx\) cover
the dual edges. Each cycle has a private edge, and their graph of
shared edges is connected. Thus they give a basis of a single
biconnected block of rank six. The first three cycles generate
the cone at \(a\) and the other three generate the cone at \(b\).
The overlap graph is a square with two leaves, with no vertex
shared by five centres. The missing shared-vertex edges \(px\)
and \(xy\) are both present only in the cone at \(b\).

In the common facet \(abcpy\), seed \(p\) and \(y\) with different
colours. Every label of \(x\) makes one of the edges \(px,xy\)
monochromatic. A fixed peel of both colours into the cone at \(a\)
is impossible. Choosing the receiving cone separately for each
colour handles this gate. On the facet \(apytu\), also seed \(p\)
and \(y\) differently and give the two private vertices \(t,u\)
different colours. The same missing-edge obstruction forces one
of the colours to use the cone at \(b\), where its private gate
vertex is absent. This rules out the per-colour receiving-cone
criterion for this cut and seed. These are paper applications of
the Lean fence and obstruction to a specific triangulation.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)

## Relative extension for a pentagon with one leaf cycle

Let a rank-six block have a triangle-link basis whose edge-overlap
graph consists of a pentagon with one leaf. Every binary labelling
of an entering facet extends to two monochromatic face regions
that are categorical in the block and retract by ambient order
fences relative to their nonempty entering traces. This allows
any number of these blocks in the rooted gluing construction.

Denote the pentagonal piece by \(A\) and the leaf by \(L\). They
share just one dual edge. The connected partition intersection
argument shows that this edge and its two facets are the entire
common dual graph. Connected primal face supports give the exact
simplicial interface \(I\), generated by those two facets. Face
supports in \(A\) remain connected because an excursion into
\(L\) can be replaced by the common dual edge or a single facet.

As in the rank-five pentagon, the core has a central facet \(S\)
with five spokes. The facet across \(S-v\) is
\(F_v=(S-v)\cup\{w_v\}\). Adjacent pentagon indices \(u,v\) have
centre \(T_{uv}=S\setminus\{u,v\}\) and a link sequence
\(v,w_u=z_0,z_1,\ldots,z_m=w_v,u\) closed by the edge in \(S\).
The four-dimensional facet-dual graph of \(A\) has exactly these
spokes and outer paths. Gluing the five cycles along their spokes
already gives rank five, so any further vertex identification
would increase the rank. A wing value \(w_p\) occurs on an outer
path only if it is one of its end wings, by connected support.
Every non-wing vertex outside \(S\) is private to a single path.
Equal wing values occur at pairs of consecutive indices, since
their spokes share a ridge and the outer graph is a pentagon.
Thus equal pairs form a matching and there are at least three
wing values.

The leaf attaches to an outer path \(P=P_{uv}\) because each
spoke is already in two cycles. Write \(T=T_{uv}\). Its ridge
is \(T+a\) and the two facets of \(I\) add the link neighbours
\(x,y\) of \(a\) on \(P\). The leaf centre is
\(R=(T-t)\cup\{a\}\) for \(t\in T\). A triangular leaf adds just
the facet \(R\cup\{x,y\}\). All additional faces contain the
edge \(xy\), which is absent from \(A\). For a long leaf that
edge is absent from \(L\). If a triangular leaf has one of
\(x,y\) in \(S\) and the other a wing, say \(x\in S\), then the
sequence places it at an end of a one-edge outer path and
\(y=w_x\). Its wing value occurs just once because any other
spoke with the same value would contain \(xy\).

A vertex \(p\in S\) supports a colour on the folded core if
every face of that colour extends by \(p\). The rank-five support
proof applies once all retained long paths contain \(p\) in
their centres and \(w_p\) has the opposite colour. At a spoke
omitting \(p\) one can then extend in \(S\), and at a short
connector omitting \(p\) one can extend in the other spoke.
With two eligible vertices having differently coloured wings
this supplies a contraction for each colour. The cone fence
relative to a simplex trace uses the support vertex even when
its colour differs from the domain's colour.

### The gate is in the core

A long leaf folds relative to the core and the rank-five
relative result applies. For a triangular leaf, retain the
vertices of \(S\), all wings and the gate \(G\). Fold all other
vertices of the core onto vertices of their path centres. On
\(P\) choose a dominator in \(R\cap T\), which also dominates
on \(L\). A triangular leaf introduces no private vertices of
its own. If either exceptional endpoint is deleted, there is no
surviving additional face. The folds fix \(G\).

If \(G\) is central, a spoke, or a short connector, every index
of \(S\) is eligible as a support. Otherwise \(G\) is internal
to a long path and use the three vertices of its centre as the
eligible indices. Let \(B\) be their set of wing values. In the
first case \(B\) has at least three members and at most two
prescribed values. In the second case it has at least two
members and at most one prescribed value. The longer path has
no internal facet containing both wing values. Thus the seed
on \(G\) can always make \(B\) nonconstant.

If \(xy\) survives, its two endpoints cannot both be prescribed
because the edge is absent from the core. Making \(xy\)
bichromatic is compatible with a nonconstant \(B\) except
possibly when \(x\) is prescribed outside \(B\), \(y\) is the only
free member of \(B\) and all the other members have the colour
opposite \(x\). For a long gate path the obstruction requires
exactly two values in \(B\). The repeated value lies wholly in
its centre, so it cannot be an end wing of that path and must
be \(y\). The endpoint \(x\) cannot be a wing. A path-private
\(x\) would force the attachment path to be the gate path,
where \(y\) is absent. Thus \(x\in S\), which makes \(y=w_x\) a
singleton by the preceding attachment geometry, a contradiction.

In the remaining obstruction, \(B\) is the set of all three
wing values, \(x\in S\) and \(y=w_x\) occurs once. Give \(y\) the
colour of \(x\) and allow the edge to be monochromatic. The
opposite colour is supported by \(x\) and has no faces outside
the core. Any vertex in \(R\cap T\) supports the colour of \(x\)
because its wing is one of the other two prescribed values.
It extends all additional monochromatic faces in the leaf
as well. Contract relative to the traces on \(G\) and pull back
by the folds.

### The gate is exclusive to the leaf

Retain the entire path \(P\) and the leaf. Fold private vertices
of other paths by the rank-five construction. They cannot
occur in the leaf, because the interface is contained in the
facets of \(P\). Eligible supports are the indices of \(T\).
The only wing values that a gate in \(L\) can prescribe are
\(w_u,w_v\). If the eligible wing set has two values, its
repeated value belongs to two indices of \(T\) and is distinct
from both end wings. It is therefore free. If there are three
values, at most two are prescribed.

For a triangular leaf, \(G=R\cup\{x,y\}\). If both endpoints
have the same colour, give the free \(t\) that colour. It is an
apex of this monochromatic trace of \(I\). A monochromatic
core face restricts to \(I\), since \(xy\) is absent from the
core, and can be enlarged by \(t\) there. If the endpoints
have different colours, both colour traces are simplices or
empty. The choice on \(t\in S\) leaves all wing colours free
subject to the seed. Distinguish two eligible wings as above.

For a long leaf at most one endpoint of \(xy\) is prescribed.
Make them bichromatic. If the eligible wing set has two values,
its repeated value is free and absent from \(P\), so it can
still be distinguished. For three values with at most one
prescribed, the single endpoint inequality and nonconstancy
are compatible. If two are prescribed, they are the two end
wings, and the remaining value is absent from \(P\) and free
to distinguish. Thus both colours again have a core support
and each trace is a simplex or empty.

For a nonempty trace choose its apex \(b\). A core face \(s\)
of this colour intersects the shared vertex set in \(q\), and
\(q+b\) lies in the trace. If \(p\) is the core support for the
colour, use the rows \(s\subseteq s+p\supseteq q+p
\subseteq q+p+b\supseteq q+b\), fixing the colour trace.
The enlarged bridge is a face by applying the core support to
\(q+b\). These rows paste with the identity on the leaf
colour region. An empty trace allows independent contractions
joined by an ambient comparability path. Contract in \(L\)
relative to the trace on \(G\) for each colour present there
and pull back along the folds. The geometric classification
and the choice of supports are paper deductions using the
existing pentagonal support and relative fence constructions.

## Relative extension for two squares sharing an edge

Use the two-squares classification above. If all centres have
a common vertex, use the cone contraction. Otherwise the centres
are \(bcd,acd,bdx,adx,bcy,acy\), with the two cyclic facets
\(F_x=abcdx\) and \(F_y=abcdy\).

Isolate the cycles centred at \(bdx,adx\). Their union is a
cone at \(d\), and the other four cycles give a cone at \(c\).
The only dual ridges shared across the cut are \(bcdx,acdx\),
both incident to \(F_x\). The exact shared subcomplex is generated
by \(F_x\), \(F_x-a+z\) and \(F_x-b+w\), for the opposite vertices
\(z,w\) at the two ridges. The symmetric cut isolates \(bcy,acy\)
and has middle facet \(F_y\).

For a prescribed facet \(G\), select a link cycle carrying it.
Use the cut at \(F_y\) when that centre is \(bcy\) or \(acy\),
and use the cut at \(F_x\) otherwise. In either case the chosen
centre lies in the middle shared facet and contains exactly one
of \(a,b\). The next argument uses the cut at \(F_x\), with the
same reasoning at \(F_y\).

If \(z=w\), the three-facet interface has one minimal missing
triple and the established relative extension applies. Otherwise
the missing edges on the shared vertices form the path
\(a-z-w-b\). Let \(A\) be the cone containing \(G\) and let
\(B\) be the other. A missing edge in \(B\) cannot have both
endpoints in \(G\). At most one of the three centre vertices of
\(G\) is on this path, and the centre vertices are all shared.
Thus with two private gate vertices there is at most one
prescribed path vertex. Alternation makes every edge present in
\(B\) bichromatic, so both colours can use \(A\). With no private
gate vertices use the shared-vertex case of the three-facet
extension.

With one private gate vertex there are at most two prescribed
path vertices. If the prescribed labels permit a proper colouring
of the edges in \(B\), both colours can again use \(A\). Otherwise
the two prescribed vertices give a parity conflict in one
component. Choose the colour absent from the private gate vertex
as the colour of the unique monochromatic edge in that component.
On the full path, the edge position can give either colour, and
no missing edge occurs in \(A\).
On two adjacent edges it is possible by choosing the middle
vertex's colour. The third edge has a free endpoint, so if it
occurs in \(A\) make it bichromatic. The chosen colour now uses
\(B\), and its gate trace is a face there. The other colour uses
\(A\). This gives relative extension for every gate.

## Triangle-free rank-six blocks in arbitrary positions

A finite triangulated PL four-ball has a categorical lower
two-cover on the face poset of its first ordinary barycentric
subdivision if every dual block has rank at most six and every
rank-six block admits a basis of interior triangle link cycles
with triangle-free edge overlap. The block-cut gluing also permits
rank-six blocks covered by the earlier relative criteria and at
most one additional arbitrary rank-six block at the root.

For a triangle-free basis, the local overlap classification gives
a tree, a square or pentagon with the remaining cycles attached,
or two squares sharing an edge. The respective arbitrary-gate
relative extensions have now been proved in all these cases.
Choose an arbitrary root, or the one unrestricted root allowed by
the earlier theorem. Extend the colours at each attached block,
fixing the trace of each colour on the entering facet. The rooted
gluing and chain-minimum argument produce the categorical lower
two-cover. The geometric classification and the case-specific
colour choices are paper deductions using the Lean fence and
one-subdivision transfer constructions. General Question 6.3
remains open.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3)
