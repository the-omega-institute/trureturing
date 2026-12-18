---
slug: frank-2026-digit-tile-boundary-dimension-limit
bibkey: frank2026cantorval
doi: 10.48550/arXiv.2612.11349
url: https://arxiv.org/abs/2612.11349v1
triage: theorem
motivation_gids:
  - D5/S1/Digit/Infinite/ResetCodebookGrowth.row_lower_radius
  - D5/S1/Digit/Infinite/ResetCodebookOrder.gelfand
---

# The digit-tile boundary dimension limit in Frank et al. Conjecture 1.2

## Problem

Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang,
*The Cantorval structure of digit tiles*, arXiv:2612.11349v1, Conjecture 1.2
in §1 and §4.1, ask for the limit

$$
\lim_{k\to\infty}\dim_H\partial K_k=1,\qquad
K_k=\left\{\sum_{j=0}^{\infty}d_j3^{-j-1}:d_j\in\{-1,0,3k+1\}\right\}.
$$

Here $k$ ranges over the positive integers and the boundary and Hausdorff
dimension are those of the usual real metric. The digit-series set is the
attractor of the three contractions $x\mapsto(x+d)/3$ specified in the
paper. [Primary conjecture](https://arxiv.org/html/2612.11349v1#S1.Thmtheorem2) ·
[Family and numerical evidence](https://arxiv.org/html/2612.11349v1#S4.SS1)

## Motivation

Write $M=3k+1$ and $\ell=\lfloor M/2\rfloor$. The digits represent all three
residues modulo three. The paper uses the folded overlap contact matrix with
heights $i,j$ from $1$ to $\ell$, whose entry counts ordered digit pairs
$(a,b)$ satisfying $|3i+a-b|=j$. When $M$ is odd, the two additional
signed overlaps at $\pm(\ell+1)$ are singletons. The nonzero integer
overlaps constitute the frontier. For $k>0$ the desired spectral identity
is the logarithm of the contact spectral radius divided by $\log 3$.
The paper gives explicit matrices for both parities. The existing spectral
results on row lower bounds and Gelfand's formula motivate a uniform
estimate in the digit-word length. [Contact rule](https://arxiv.org/html/2612.11349v1#S3.E6) ·
[Library note](../Library/Geometry/frank2026cantorval.md)

## Gap

A uniform estimate valid as $M$ grows is needed to pass from numerical
dimensions to an all-order limit. In addition to the exact contact-entry
correspondence, a Euclidean lower bound needs control of the mass of short
real intervals under the path projection, including distinct labels with
coincident images. The settling theorem uses Mathlib's `dimH` of
`frontier (FrankContact.tile k)` for all natural $k$ and the ordinary
filter limit at infinity. In positive orders the checked stronger facts
are $2\le\rho_k<3$ and
$\dim_H\partial K_k=\log\rho_k/\log 3$. The all-natural statement also
covers the zero-dimensional boundary at order zero and the empty-core radius.

## Route

**Uniform survival.** For a signed displacement $s$ and input digit $a$,
the unique output digit $b$ with $s+a-b$ divisible by three gives the
reverse update $s'=(s+a-b)/3$. On $|s|\le\ell$ the update stays within
the range, and zero is absorbing. A word of length $T$ ending at zero
expresses its initial state as $s=MA+B$, with $A$ and $B$ length-$T$
balanced ternary sums of the ordered digit-indicator differences. If
$T\ge1$ and $3^T\le M$, the possible interval for $B$ has width
$3^T-1<M$. Hence $s$ determines both balanced ternary vectors. When
$s\ne0$ at least one coordinate pair is nonzero, and the six nonzero
ordered differences of the three digit-indicator vectors are distinct.
Every absorbing word therefore has the same input at one position.
There are at most $3^{T-1}$ such words, leaving at least $2\cdot3^{T-1}$
survivors. This is `FrankAbsorption.survivingInputs_card_ge`.

Folding absolute displacements counts the reverse paths with all their
multiplicities. `FrankContact.transition_eq_contact_transpose` identifies
the reverse count matrix with the transpose of the forward contact matrix
$C_k$. Its $T$th power has every row sum at least $2\cdot3^{T-1}$
by `power_row_sum_lower`. The corresponding normalized matrix
$C_k^{\mathsf T}/3$ thus has every $T$-step survival probability at least
$2/3$. Gelfand's formula and the row estimates yield

$$
3(2/3)^{1/T}\le\rho_k<3
\qquad (k>0,\ 1\le T,\ 3^T\le M).
$$

For strictness, a sufficiently long word using only $0,-1$ can absorb
each core state, so an appropriate power of the normalized matrix has
every row sum strictly below one. Taking
$T=\lfloor\log_3 M\rfloor$ proves $\rho_k\to3$.
The spectral declarations are `contactRadius_lower`,
`contactRadius_lt_three_all` and `contactRadius_tendsto`.

**Euclidean dimension.** For $O_s=K_k\cap(K_k+s)$,
`FrankContact.mem_overlap_iff_forward` gives the actual signed recursion
with next displacement $3s+b-a$ when the two chronological labels are
$a$ for $x$ and $b$ for $x-s$. Compactness, coverage of the line by integer
translates and the nullity of nonzero overlaps establish
$\partial K_k=\bigcup_{0<|s|\le\lfloor(M+1)/2\rfloor}O_s$ in
`frontier_tile_eq_overlaps`. The nullity follows by repeated absorption loss on the full integer overlap
range. With $R=\lfloor(M+1)/2\rfloor$ and $N=2R+1$, a depth-$Nb$ cover uses
at most $(2R+1)(3^N-1)^b$ affine tile copies of diameter
$(M+1)3^{-Nb}/2$, so its total interval length tends to zero.
The signed and folded core radii agree by
`signedContactRadius_eq_contactRadius`. A strongly connected block of
the signed core attains $\rho_k$ and admits a positive Perron vector.
The actual labelled path probability in
`exists_maximal_signedComponent_probability` has all length-$n$
cylinder masses at most $A\rho_k^{-n}$ for a finite constant $A$.

For chronological words $u,v$, let $P(u)$ and $P(v)$ be their integer
base-three prefix values, with the first label most significant. Their
terminal displacement is $t=3^ns+P(v)-P(u)$ and their Euclidean cylinder
image lies in $(P(u)+O_t)/3^n$. Fixing $P(u)$ and $t$ determines both words
by residue injectivity. Lattice separation shows that a set of diameter
at most $3^{-n}$ can meet images with at most
$\lfloor1+\operatorname{diam}K_k\rfloor+1$ different integer first-prefix
values. For any fixed allowed finite state set $S$, at most
$(\lfloor1+\operatorname{diam}K_k\rfloor+1)|S|$ labelled prefix images meet
that set, uniformly in $n$ (`enteringPrefixes_card_le`). Consequently the
real pushforward has mass at most a constant times $\rho_k^{-n}$ on every
such set. Choosing the adjacent scale for an arbitrary small positive
diameter gives a Frostman bound with exponent
$\alpha_k=\log\rho_k/\log3$. Zero-diameter sets are handled by shrinking
scales. `le_dimH_overlap_of_exponential_cylinders` gives
$\dim_H O_s\ge\alpha_k$ for a supported initial state.

For the upper bound, forward labelled cylinders have diameter
$3^{-n}\operatorname{diam}K_k$, and their core counts are bounded by
row sums of $C_k^n$. For any $d>\alpha_k$, choose $\rho_k<q<3^d$.
Gelfand's formula bounds the count by $q^n$ eventually, so the
$d$-dimensional Hausdorff cover sums tend to zero. The points whose
paths terminate outside the core form a countable exceptional set of
images of singleton overlaps. This establishes `dimH_overlap_le_contactRadius`.
Together these estimates give `dimH_frontier_eq_contactRadius_all` and
the component attainment theorem. In particular,

$$
1-\frac{\log(3/2)}{T\log3}\le\dim_H\partial K_k<1
\quad(k>0,\ T=\lfloor\log_3(3k+1)\rfloor).
$$

The uniform limit follows through both parities by the spectral squeeze
and the ambient real dimension bound. The proof of
`dimH_frontier_tendsto_one` directly uses the geometric lower bound,
continuity of the logarithm at three, and the upper bound
$\dim_H\mathbb R=1$. [Preregistered argument](https://github.com/the-omega-institute/trureturing/issues/45267#issuecomment-7826038192)

## Falsifier

An admissible positive $T$ and nonzero bounded displacement with more
than $3^{T-1}$ absorbing input words would refute the uniform survival
claim. A failure of the digit-pair count identity or a real cylinder
multiplicity exceeding the stated bound would refute the corresponding
bridge. For the quantified limit itself, a positive fixed gap below one
along an unbounded sequence of positive orders would refute Conjecture 1.2.

## Evidence

The direct theorem is
`D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_tendsto_one`.
The same module gives `dimH_frontier_eq_contactRadius_all`,
`dimH_frontier_lt_one` and
`exists_maximal_signedComponent_overlap_dimH_eq`.
The checked scratch theorem and its explicit axiom check use
`propext`, `Classical.choice` and `Quot.sound`. The Lean exact-statement
checks and kernel replays for the eleven source modules passed. Canonical
repository admission and freezing remain integration obligations.
[Formal source](../D5/S3/Geometry/FrankTiles/BoundaryDimension.lean) ·
[Checked theorem report in #45267](https://github.com/the-omega-institute/trureturing/issues/45267#issuecomment-7827903101)

## Triage

Theorem-level resolution of the precise published limit, including both
parities. The strict pointwise bound and exact spectral identity concern
this same digit family. The proof's scope is the Euclidean Hausdorff
dimension of these tile boundaries.

## ASSUMED-UNVERIFIED

The conjecture and graph framework belong to the primary authors and
their cited literature. Frank et al. expressly cite Keesling [12, §2]
in support of the conjecture. The indexed results concern strict dimension
bounds and examples near the ambient dimension. The full examples section
was unavailable, so exact coverage of this family by Keesling remains
unverified. The bounded literature screen recorded in #45267 found no
covering settlement. Worldwide priority, including any first-proof claim,
remains unverified. [Keesling DOI](https://doi.org/10.1016/S0166-8641(98)00031-5) ·
[Preregistration and literature screen](https://github.com/the-omega-institute/trureturing/issues/45267)
