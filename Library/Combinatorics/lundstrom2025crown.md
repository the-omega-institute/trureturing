---
bibkey: lundstrom2025crown
authors: Teemu Lundström and Leonardo Saud Maia Leite
year: 2025
title: "Order polytopes of crown posets"
doi: 10.48550/arXiv.2504.05123
url: https://arxiv.org/abs/2504.05123v3
claim: "Original v3 target, Conjecture 3.7: for every positive integer n, the full geometric f-vector of the order polytope of the crown on 2n vertices is log-concave. Theorem 3.6 supplies the face-count formula, not a proof of this conjecture."
strata_touched:
  - D5/S3/Combinatorics/Geometry/CrownOrderPolytope
  - D5/S3/Combinatorics/Geometry/CrownOrderPolytopeFaceCounts
  - D5/S3/Combinatorics/Geometry/CrownOrderPolytopePositive
  - D5/S3/Combinatorics/Geometry/CrownOrderPolytopeLogConcavity
  - D5/S3/Analytic/RealRootedCoefficientNewton
license: citation-only
triage: anchor
---

# Crown order polytopes and Conjecture 3.7

## Verified locator

DOI: 10.48550/arXiv.2504.05123

URL: https://arxiv.org/abs/2504.05123v3

The inspected primary version is arXiv:2504.05123v3, submitted at
`2025-12-09T17:39:28Z`. The definitions, enumeration, and conjecture below
come from its 25-page PDF and HTML. The PDF SHA-256 is
`90581682c5daf1125ccf1bc937a581aa4c0d43254e0d4c62fca5553299864400`;
the arXiv HTML SHA-256 is
`9e6cbda3cc5a9793adf3781afc374d58d29f5df43d29ee39ebf5f04f431f2abd`.
These identify the inspected files, not a claim that a later download has
identical bytes. The inspected record also reported the journal DOI
`10.1016/j.ejc.2025.104304` (European Journal of Combinatorics); this note
does not establish any further journal-publication chronology. The original
mathematical target remains pinned to the versioned v3 text.
The inspected HTML states the arXiv perpetual non-exclusive license.
This note supplies citation, a short quotation, and mathematical mapping;
it does not redistribute the paper or assert a software license for it.

Conjecture 3.7 states on PDF page 12 and in the corresponding HTML:

> For any positive integer n, the entries of the f-vector of O(C₂ₙ) form a log-concave sequence.

Here `O(C₂ₙ)` transcribes the source's calligraphic order-polytope notation.
The preceding paragraph reports tests for `n = 1,...,200` and explicitly
says the authors were unable to prove the assertion for every `n`.
That experiment is neither a domain restriction nor a universal proof.

## Source and delivery chronology

The repository's formal result was delivered in
[PR 8714](https://github.com/the-omega-institute/trureturing/pull/8714),
merged at `2026-09-20T09:08:33Z` as
`1fce15789f3bb988cf6df49ff7cfe560d16a08c8` from final head
`52b788c222ff73b3594088c98f1bc4aabb942351`. Required CI run
`35498693398` completed with conclusion `SUCCESS`; its build, engineering,
current and delta checks succeeded. The prior delivery audit also
succeeded.

The arXiv record gives the later v4 submission time as
`2026-09-22T11:25:57Z`. In v4 Section 3.1,
[Theorem 3.12](https://arxiv.org/html/2504.05123v4#S3.SS1) proves the result
for `n>=2`, using Lemmas 3.9 and 3.13, a Chebyshev-root route, and the needed
low-coefficient corrections; the unversioned record is
[arXiv:2504.05123](https://arxiv.org/abs/2504.05123). Because the v4 submission
postdates the recorded merge, it does not by itself establish a pre-delivery
source resolution or worldwide priority.

## Geometric object and hypotheses

The introduction defines the crown on `[2n]` by
`1 < 2 > 3 < ... > 2n-1 < 2n > 1`. Section 2 defines its order
polytope as the real vectors in `[0,1]^(2n)` satisfying `x_i <= x_j`
for all order comparisons. In Lean, source vertex `j` is coordinate
`j-1 : Fin (2*n)`. Thus zero-based even vertices are the lower vertices;
`crownRelation` compares each with its cyclic successor and predecessor.
The resulting set is `CrownOrderPolytope.crownOrderPolytope n`.
At `n=1` the two neighbor descriptions coincide, giving a two-element
chain and a triangle, not a simple cycle of length at least three.

The source defines the full f-vector as `(f_-1,f_0,...,f_(2n))`.
The empty face and whole polytope both occur. Lean uses actual exposed
faces of the real polytope. For a polytope these are the usual geometric
faces; the formalization proves its face/partition correspondence from
the defining affine inequalities. `crownGeometricFaceCount n d` is
`Nat.card` of the nonempty exposed faces whose affine-span direction
has real `Module.finrank` equal to `d`. It is not defined by a counting
formula. `crownGeometricFVector n : Fin (2*n+2) -> Nat` has entry zero
equal to one and entry `k>0` equal to that geometric count at `k-1`.

The target quantifies `n,k : Nat`, `0<n`, `0<k`, `k<2*n+1` and asserts
`F(n,k-1)*F(n,k+1) <= F(n,k)^2`. These are every internal index of
the full vector. There is no assumed face formula, real-rootedness,
asymptotic qualification, or finite cutoff in the target's hypotheses.

The 19-module formal chain is canonically frozen. Its final declaration,
`CrownOrderPolytopeLogConcavity.crownGeometricFVector_log_concave`,
has a typed `Proved` claim in the matching Scribe document bound to
`Problems/crown-order-polytope-log-concavity.md`. The displayed formula
is a handwritten presentation of that compiled declaration with `F`
defined as the full geometric vector. Only the full named conjecture is
the resolution target; the prerequisite freeze count is not a KPI. The
merged delivery retains exactly one historical resolution credit; the later
v4 source status introduces no second claim or KPI.

## Published prerequisites and formal correspondence

| Source | Formal content and scope |
| --- | --- |
| Section 2; Theorem 3.1, attributed there to Stanley [20] | `CrownOrderPolytope`, `CCP`, and `Dimension` construct the actual face/connected-compatible-partition correspondence and prove dimension equals quotient-block cardinality minus two for nonempty faces. |
| Lemma 3.2 and its proof | `CycleCuts`, `CyclePartitions`, and `OddBlocks` express connected cyclic blocks, parity, compatibility, and lower/upper extremality. `CycleIntervals` separately proves the interval description and has no D5 importer. Cycle arguments explicitly require `n>=2`. |
| Proposition 3.3(i)-(iii) | `EndpointMergers`, `EndpointRecovery`, and `TwoExceptions` implement source-selected endpoint merging, its inverse, all quotient sizes at least three, and the two exceptional two-block partitions. |
| Lemmas 3.4 and 3.5 | `Enumeration`, `MarkedCuts`, and `SelectionCounts` construct parity-adjusted compositions, marked cuts, actual quotient-block counts, and the selection sum, including the one-block edge. |
| Theorem 3.6 | `FaceCounts` proves the geometric formula for `n>=2`; `Positive` supplies the separate chain case and proves the same formula for every `n>0`. |

Theorem 3.6 is
`f_d = delta_d + sum_(i=2)^(2n) sum_(m=1)^(floor(i/2))
(2n/i) choose(i,2m) choose(n+m-1,i-1) choose(2m,i-d)`, where
`delta_0=2`, `delta_1=1`, and all later corrections vanish.
The binomial coefficient is zero when its lower index is negative or
larger than its upper index. Lean's natural subtraction would lose the
negative-index condition; the actual sum therefore uses
`if d <= i then Nat.choose (2*m) (i-d) else 0`.
Its natural division by `i` is justified by the counting proof before
transport to the rational scalar expression.

These correspondences formalize published mathematics. Their
implementation details are not an assertion of new enumerative results.
The source's introductory `4n` facet observation uses the nondegenerate
cycle picture; it must not be used at `n=1`, where the vector is
`(1,3,3,1)`. The Lean chain argument handles that boundary explicitly.

## Contribution and classical ingredients

Write `A(n,m)=(n/m) choose(n+m-1,2m-1)` and
`S_n(X)=sum_(m=1)^n A(n,m)(1+X)^(n+m)`. `Scalar` proves
`f_d = 2*[d=0] + [d=1] + coeff(S_n,d)` for every positive `n`.
`Chebyshev` proves `X Q_n(X)=2(T_n((X+2)/2)-1)` with
`Q_n(X)=sum_(m=1)^n A(n,m)X^(m-1)`; hence
`S_n(X)=2(1+X)^n(T_n((X+3)/2)-1)`.

The final proof factors `T_n-1` by parity, retaining squared factors and
their repeated roots. It obtains real splitting of the auxiliary `S_n`
from the pinned Chebyshev root API. The licensed upstream Newton inequality
give `(j+1)s_(j+1)^2 >= (j+2)s_j s_(j+2)`.
For `n>=2`, the additional bounds `s_0>=n^2` and
`s_0<=s_1<=2n s_0` prove all three affected comparisons:
`s_1+1 <= (s_0+2)^2`, `(s_0+2)s_2 <= (s_1+1)^2`, and
`(s_1+1)s_3 <= s_2^2`. All other comparisons follow from Newton.
The actual `n=1` vector supplies both internal inequalities separately.

`RealRootedCoefficientNewton.esymm_mul_esymm_le_sq_esymm` is the reduced
elementary-symmetric Newton inequality transplanted from the immutable
upstream source identified in `tao2026newton.md`. It is classical
mathematics. Its derivative-root reduction and strong induction retain
multiplicities. The Crown proof applies it to `p.roots.map Neg.neg` at
index `p.natDegree-k-2`; the pinned Vieta formula supplies the coefficient
conversion inside that proof. The leading coefficient is squared, and
the extra degree factor is discarded by a nonnegative-square estimate.
When `k+2` exceeds the degree, that coefficient vanishes. There is no
standalone coefficient-conversion theorem or independent Newton reproof.

Remark 3.8, PDF page 13, explicitly says the actual f-polynomials displayed in Table 1
are not real-rooted, even under the alternative convention omitting the
empty and whole faces. The proof claims splitting only for the auxiliary
scalar polynomial; it makes no real-rootedness claim for the actual
f-polynomial or any h/Ehrhart polynomial.

## Historical bounded library-first and pre-delivery audit

The following records the bounded pre-delivery audit used for the formal
delivery; it is historical, not a present-tense assertion that the source
remains unresolved. On 2026-09-20 it inspected repository D5 sources and pinned
Mathlib at `db584cd6d46c92f209a44c0f1c829460d327499d`, with Lean
`v4.33.0`. The semantic pattern `newton|laguerre|log.?concav|real.?root`
matched 12 Mathlib files; adding `crown.*polytop` for D5 matched 99 files.
The targeted coefficient/inequality and derivative searches found the
current Crown/Newton chain and Mathlib's
`Polynomial.card_roots_le_derivative`, but no public exact general
coefficient-Newton theorem elsewhere in the inspected scope.
Repository `SourceJensenPositiveExtension` already contains a private
`laguerre_splits`; this is acknowledged prior formal work, not a public
coefficient API. Newton power-sum identities and Newton-Hankel root
criteria have different conclusions. The pinned split-polynomial and
Chebyshev root APIs are used directly inside the content proofs.
This bounded name/shape audit is not an exhaustive semantic search.

The bounded public API search identified an upstream candidate:
[Mathlib PR 42876](https://github.com/leanprover-community/mathlib4/pull/42876),
open and unmerged when inspected on 2026-09-20, with head
`e3c1793d0e097d9b8d782a323e91c99c2ef0d64c`.
Its `Mathlib/Analysis/MeanInequalitiesSymmetric.lean` (231 lines,
SHA-256 `daab9424b8817d3e6bf62f14fe1bfb1c35cf96a47157897d46af2f64a70da2f2`)
defines `Multiset.nesymm` and proves
`Multiset.nesymm_mul_nesymm_le_sq_nesymm` for every real multiset and
natural index, together with the degree-sharp unnormalized forms
`esymm_mul_esymm_le_sq_esymm` and `esymm_mul_esymm_le_sq_esymm'`.
The public source supplies the derivative/root argument and its
elementary-symmetric prerequisites. It is outside the pinned dependency
set. Its immutable `lean-toolchain` is
`leanprover/lean4:v4.34.0-rc1`, whereas this repository uses `v4.33.0`;
thus direct dependency admission fails the toolchain-equality requirement.
The local port retains the reduced Newton result, with its normalization
prerequisites internal to the proof. The full Apache license, all source
copyrights, immutable source hashes, modifications, and the condition for
retirement at this repository's future Mathlib pin are preserved in
`tao2026newton.md`. The toolchain and dependency pins are unchanged.
The GitHub issue/PR query `repo:leanprover-community/mathlib4 Newton inequality`
returned seven entries (`incomplete_results=false`); these are a bounded
API search, not all third-party Lean libraries.

For prior resolutions, OpenAlex's title query `Order polytopes of crown posets`
returned 44 indexed matches; the first 25 metadata records were inspected.
The narrower query `crown order polytope log concavity` returned eight
records, all inspected at metadata level. Neither inspected result set
identified an exact resolution. The two indexed records for the journal
DOI, `W4416118597` and `W7125216265`, had zero results in their combined
citing-work query. That zero is not a reliable absence claim:
[arXiv:2607.22767v1](https://arxiv.org/abs/2607.22767v1),
*Greedy Records and Bernstein Transfers for Fence and Circular-Fence Order
Polynomials* (the HTML title; the index reverses the first two phrases),
was found in the title search and its full HTML explicitly
cites the Crown paper as reference 12. Its inspected abstract and circular
section concern coefficients of order polynomials and Kahane's circular-fence
conjecture. The text searches for `log.concav` and `f.vector` each returned
zero matches; no resolution of the present geometric conjecture was found
in that inspected text. Its HTML SHA-256 is
`28c982cfc8a368137dec0de30d942263951843a042b7b0e2528eabdb0fd022ac`.

At that pre-delivery cutoff, the inspected primary v3 still labeled the
target a conjecture. The historical search established only bounded
findings: other title-search hits were not all read in full, and it did not
establish worldwide priority. Its metadata searches did not rule out an
unindexed proof or a resolution inside a work with a different title.
Issue 8670 remains the preregistration. The pre-freeze native
reviews, including source fidelity and the Newton license, were approved;
PR 8714, its required CI and its delivery audit subsequently completed as
recorded above. The later v4 theorem updates the current source status but
does not recompute the historical search or create another resolution claim.

## The 13-gon counterexample to polygon face-lattice Ehrhart nonnegativity

Let $P$ be any convex 13-gon, let $Q=\mathcal L(P)$ be its full face lattice ordered by inclusion, and let $E(t)$ be the ordinary Ehrhart polynomial of its order polytope $\mathcal O(Q)$. Then

```math
[t]E(t)=-\frac{298495711}{35302608}<0.
```

This coefficient gives a negative answer to Lundström and Saud Maia Leite's Question 6.4 in arXiv v1 and the journal, and to the identical Question 6.5 in arXiv v5. [v1, §6, p. 22](https://arxiv.org/pdf/2504.05123v1#page=22) · [Journal, §6, printed p. 22](https://aaltodoc.aalto.fi/bitstreams/60f3b401-6e20-4160-9e07-3fc8d95a545e/download#page=23) · [v5, §6, p. 33](https://arxiv.org/html/2504.05123v5#S6.Thmthm5)

### From the order polytope to integer counts

A point of $t\mathcal O(Q)$ with integer coordinates is a weakly order-preserving face labeling in $`\{0,\ldots,t\}`$ for each integer $t\ge0$. Adding one to every label gives the usual weak order polynomial evaluation $E(t)=\Omega_Q(t+1)$. The 28 coordinates consist of 13 vertices, 13 edges, the empty face and the whole polygon. Assigning levels $1/5,2/5,3/5,4/5$ to the four ranks gives strict inequalities and hence full dimension. The polytope is integral because a feasible vector is a convex combination of the indicators of its upper level sets, weighted by the successive gaps between levels in $[0,1]$. Ehrhart's theorem therefore gives $\deg E=28$. The shift also appears in Stanley's Theorem 4.1 and §4 of the original paper. [Stanley, Two poset polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf) · [v1, §4, p. 13](https://arxiv.org/pdf/2504.05123v1#page=13)

Fix labels $a\le b$ on the empty and full faces, and put $d=b-a$. Number the vertices cyclically and let edge $r$ join vertices $r$ and $r+1$ modulo 13. For fixed vertex labels $u,v$ at its endpoints the edge label can be any of $\max(u,v),\ldots,b$. On reversing the vertex labels to indices $i=b+1-u,\ j=b+1-v$, this gives $\min(i,j)$ choices. Each vertex and edge is labeled once in the cyclic product, and the distinguished first vertex fixes the starting point. Thus the sum of products is exactly $\operatorname{tr}(M_{d+1}^{13})$, where $M_m=(\min(i,j))_{1\le i,j\le m}$. There are $t+1-d$ choices of $a$ for a span $d$. Consequently

```math
E(t)=\sum_{d=0}^{t}(t+1-d)\operatorname{tr}(M_{d+1}^{13})
=\sum_{s=0}^{t}\sum_{d=0}^{s}\operatorname{tr}(M_{d+1}^{13}).
```

Both sums start at zero with inclusive upper limits. At $d=0$ all labels are forced, and at $t=0$ this gives $E(0)=1$.

### Two exact calculations

For the first calculation, let $A$ be the $m\times m$ lower triangular matrix of ones. Then $M_m=AA^{\mathsf T}$ and $\det M_m=1$. The inverse of $A$ has diagonal 1 and subdiagonal $-1$. Consequently $M_m^{-1}$ has diagonal $2,\ldots,2,1$ and adjacent entries $-1$. Reversing the coordinate order and expanding the resulting tridiagonal determinant gives $F_m(z)=\det(M_m^{-1}-zI)=\det(I-zM_m)$ with

```math
 F_0=1,\qquad F_1=1-z,\qquad F_m=(2-z)F_{m-1}-F_{m-2}.
```

For $c_{m,k}=(-1)^k\binom{m+k}{2k}$ with coefficients outside the range $0\le k\le m$ set to zero, two applications of Pascal's identity give $c_{m,k}=2c_{m-1,k}-c_{m-2,k}-c_{m-1,k-1}$. This proves the determinant coefficients from the initial values. Expanding the logarithmic derivative of $\prod_i(1-z\lambda_i)$, where $\lambda_i$ are the eigenvalues of $M_m$, gives

```math
 -z F_m'(z)=F_m(z)\sum_{r\ge1} p_r z^r,\qquad
 p_r=\operatorname{tr}(M_m^r)=-r c_{m,r}-\sum_{k=1}^{r-1}c_{m,k}p_{r-k}.
```

Taking two prefix sums gives the 29 values of $E$ at the nodes $0,\ldots,28$. Newton interpolation gives $E(t)=\sum_{k=0}^{28}\Delta^k E(0)\binom{t}{k}$. For $k>0$, extracting $t$ from the falling factorial shows that $[t]\binom{t}{k}=(-1)^{k-1}/k$.

The second calculation keeps each vertex-to-edge and edge-to-vertex transition separate. On relative labels $0,\ldots,m-1$ the number of walks ending at edge label $e$ is the prefix sum of the counts at vertex labels $v\le e$. The count at the next vertex label $w$ is the suffix sum over $e\ge w$. Start at each possible first label and keep only walks returning to it after 13 pairs of transitions. Sum over actual label pairs $0\le a\le b\le t$. For the Lagrange basis at nodes $0,\ldots,28$, the coefficient of $t$ in the basis polynomial at node zero is $-\sum_{i=1}^{28}1/i$. At node $i>0$ it is $(-1)^{i-1}\binom{28}{i}/i$, obtained by taking the coefficient of the factor $t$ and evaluating the remaining factors at zero.

The following Python derives the samples in both ways and checks the coefficient by both interpolation formulas using integer arithmetic. Its only polygon has 13 sides.

```python
from itertools import accumulate
from math import comb, factorial, gcd


def newton_trace(m):
    coefficients = [(-1)**k * comb(m + k, 2*k) for k in range(14)]
    traces = [0]  # Only traces with positive index are used.
    for r in range(1, 14):
        previous = sum(coefficients[k] * traces[r-k] for k in range(1, r))
        traces.append(-r * coefficients[r] - previous)
    return traces[13]


def closed_walks(m):
    total = 0
    for start in range(m):
        counts = [int(v == start) for v in range(m)]
        for _ in range(13):
            at_edge = list(accumulate(counts))
            counts = list(accumulate(reversed(at_edge)))[::-1]
        total += counts[start]
    return total


degree = 28
scale = factorial(degree)
traces = [newton_trace(m) for m in range(1, degree + 2)]
via_trace = list(accumulate(accumulate(traces)))
walks = [closed_walks(m) for m in range(1, degree + 2)]
via_walk = [
    sum(walks[b-a] for b in range(t + 1) for a in range(b + 1))
    for t in range(degree + 1)
]
assert via_trace == via_walk

differences = via_trace
newton = 0
for k in range(1, degree + 1):
    differences = [right - left for left, right in zip(differences, differences[1:])]
    newton += (-1)**(k-1) * (scale // k) * differences[0]
lagrange = sum(
    (scale // i) * ((-1)**(i-1) * comb(degree, i) * via_walk[i] - via_walk[0])
    for i in range(1, degree + 1)
)
assert newton == lagrange < 0
divisor = gcd(newton, scale)
assert (newton // divisor, scale // divisor) == (-298495711, 35302608)
print(f"{newton // divisor}/{scale // divisor}")
```

The two integer calculations give $`28!\,[t]E(t)`$ and print `-298495711/35302608`. The argument from the face lattice to the samples and from the samples to the coefficient is the mathematical proof. The separate Lean check verifies the integer Lagrange identity and its sign on the 29 supplied samples. Its axiom report lists `propext`. The separate scratch theorem `CrownHart.polygon13_counterexample` checks all natural dilations on the explicit 28-face poset and the same negative coefficient. Its axiom closure is `propext`, `Classical.choice` and `Quot.sound`. The written argument identifies this poset with that of a convex 13-gon.

### Source status and attribution

The arXiv v1, v2 and v3 texts and the journal article leave this statement open under Question 6.4. The v4 and v5 texts carry it over as Question 6.5 with the same quantifier $n\ge3$. The papers' seven-gon example gives $[t]\Omega_{\mathcal L(P_7)}(t)=-3/1430$. After the shift the seven-gon's ordinary Ehrhart linear coefficient is $1523/180$. Theorem 3.12 in v5 proves log-concavity for the crown $f$-vector. [arXiv version history](https://arxiv.org/abs/2504.05123) · [Journal DOI](https://doi.org/10.1016/j.ejc.2025.104304) · [v5, Theorem 3.12](https://arxiv.org/html/2504.05123v5#S3.SS1)

Ferroni, Morales and Panova cite the Gessel–Krattenthaler determinant for cylindric shapes in their v1 Theorem 7.2 and prove circular-fence order-polynomial positivity in v3 Theorem 7.7. Their circular zig-zag in v3 Example 7.8 is the vertex–edge crown. The full face lattice adds two elements, and summing over their labels is essential to this question. Liu and Tsuchiya establish nonpositivity examples for general order polytopes in a family of ordinal sums of antichains. The scope of this source check leaves priority for the polygon-specific witness undetermined. [Ferroni–Morales–Panova, v1 §7.2](https://arxiv.org/html/2503.16403v1#S7.SS2) · [Ferroni–Morales–Panova, v3 Theorem 7.7 and Example 7.8](https://arxiv.org/html/2503.16403v3#S7.Thmtheorem7) · [Liu–Tsuchiya](https://arxiv.org/abs/1806.08403)

The public forecast assigned probabilities $0.65$ and $0.30$ to independently certifying a negative coefficient of the ordinary Ehrhart polynomial for some $3\le n\le96$ and $0\le j\le2n+2$. Its criterion required the actual face-lattice counts and shift and two independently derived exact calculations. The witness $(n,j)=(13,1)$ meets that criterion. [Issue #37408](https://github.com/the-omega-institute/trureturing/issues/37408) · [Registered forecast](https://github.com/the-omega-institute/trureturing/issues/37408#issuecomment-7306889335)
