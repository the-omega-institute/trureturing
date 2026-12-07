---
bibkey: girard2022mixedunitaryrank
authors: Mark Girard; Debbie Leung; Jeremy Levick; Chi-Kwong Li; Vern I. Paulsen; Yiu-Tung Poon; John Watrous
year: 2022
title: On the Mixed-Unitary Rank of Quantum Channels
doi: 10.1007/s00220-022-04412-y
url: https://arxiv.org/abs/2003.14405
claim: "The symmetric Werner–Holevo channel has minimal mixed-unitary rank exactly when the complex symmetric matrix space has a Hilbert–Schmidt orthogonal unitary basis. Girard et al. prove this rank for positive even dimensions and dimension three and conjecture it for every positive dimension."
strata_touched:
  - D5/S3/Quantum/QuantumChannels/WernerHolevo/AffineNineRank
  - D5/S3/Quantum/QuantumChannels/WernerHolevo/AffineNineWernerHolevo
  - D5/S3/Quantum/QuantumChannels/WernerHolevo/TransversalNineGluing
  - D5/S3/Quantum/QuantumChannels/WernerHolevo/ChirpedBasisEndpoint
  - D5/S3/Quantum/QuantumChannels/WernerHolevo/Chirped69BasisEndpoint
license: citation-only
triage: anchor
---

# Girard et al., mixed-unitary rank of quantum channels

## Verified locator

The journal article appeared in Communications in Mathematical Physics
394, 919–951 (2022). Section 6 contains equations (117)–(119),
Theorems 19, 21, and 23, and the conjecture after Theorem 23.
[Journal DOI](https://doi.org/10.1007/s00220-022-04412-y)
[ArXiv record](https://arxiv.org/abs/2003.14405)

## Rank criterion and known cases

Section 6 defines the symmetric Werner–Holevo channel as
$\Phi^+(X)=(\operatorname{tr}(X)I+X^\mathsf{T})/(n+1)$. Its
unnormalized Choi matrix is $2P_+/(n+1)$, with $P_+$ the
projection onto the symmetric tensor subspace. The Choi rank is
$n(n+1)/2$. Each unitary conjugation contributes a rank-one Choi
matrix, so a mixed-unitary decomposition needs at least that many
terms. [Primary paper, equations (117)–(119)](https://arxiv.org/pdf/2003.14405)

Theorem 19(1) equates attainment with a Hilbert–Schmidt orthogonal
basis consisting of complex symmetric unitaries. The proof uses
vectorization to identify the symmetric matrix space with the range of
$P_+$. The vectors obtained by dividing the basis matrices by
$\sqrt n$ resolve $P_+$. The resulting decomposition has equal
weights $2/(n(n+1))$. Theorems 21 and 23 supply all positive even
dimensions and dimension three. The concluding paragraph after Theorem
23 conjectures minimal mixed-unitary rank in every positive dimension.
[Primary paper, Theorems 19, 21, and 23](https://arxiv.org/pdf/2003.14405)

The project's affine construction treats $n=9^d$ for every natural
exponent $d\ge2$, beginning at $n=81$.
It uses affine lines of order nine, followed by distinct edge sums
across each parallel class and additive characters. The resulting
unitaries form an orthogonal basis of the entire complex symmetric
matrix space of dimension $n(n+1)/2$. The Lean theorem gives the
least length of a finite mixed-unitary decomposition in these
dimensions. The conjecture for every positive dimension remains open.

Levick and Rahaman prove attainment for primes congruent to seven
modulo eight. Ma gives rigorous interval certificates for odd
dimensions through 67.
[Levick–Rahaman, Corollary 3.12](https://arxiv.org/abs/2105.00975)
[Ma, Theorem 10](https://doi.org/10.5281/zenodo.24246318)

## The order-27 seed for transversal gluing

Qiyuan Ma's Hexagon preprint 2611.00505v1, §4, Theorem 10 (p. 5)
and Table 1 (p. 6, row $n=27$), gives a full Hilbert–Schmidt
orthogonal basis of 378 symmetric unitary matrices in order 27.
The version 1.1 Zenodo supplement includes the archive `code.zip`.
From its `sym-unitary-code` directory, run `certify.py` with the
arguments `27 --from-center` to read `centers/cert_sol_n27.npy`.
This reproduces the Krawczyk inclusion in 128-bit Arb ball
arithmetic on the archived box of radius $10^{-9}$.
[Ma, §4, Theorem 10 and Table 1](https://hexagonmath.org/pdf/2611.00505v1#page=5)
[Zenodo supplement, version 1.1](https://doi.org/10.5281/zenodo.24246318)

The Lean gluing extends a full order-$m$ basis to order $9m$ given
a resolvable transversal design $\mathrm{TD}(9,m)$ and $3\mid m$.
Finite fields supply the design for $m=3^r$ when $r\ge2$.
The power-of-three rank theorem takes the full order-27 basis as an
explicit hypothesis. It uses induction for odd exponents and the
affine power-of-nine result for even exponents. The Lean kernel
checks this implication. Ma's order-27 seed has the separate
interval verification described above.

## Chirped construction in order 73

Qiyuan Ma's *Symmetric Unitary Orthogonal Bases in Odd Dimensions*,
Hexagon 2611.00505v1, §2, Theorem 5 (p. 3), separates the
Hilbert–Schmidt pairing of chirped circulants into a seed pairing and
a quadratic character sum. Section 5.2, Proposition 12 (p. 7),
reduces the prime-order construction to the correlations within one
multiplicative orbit and its pairing with one fixed unchirped seed.
Ma's Theorem 10 (p. 5) certifies odd orders through 67.
[Ma, Theorems 5 and 10 and Proposition 12](https://zenodo.org/records/24246318/files/paper.pdf)

In order 73, the 36 shifted chirped seeds and one fixed unchirped seed
give 37 seed vectors. The formal certificate uses 37 real Cayley
coordinates and checks a unique zero on the closed sup-norm ball of
radius $2^{-30}$ about the supplied dyadic center. Integer replay checks
the residual, derivative defect and preconditioner bounds. The analytic
proof identifies the replay with the exact system and bounds derivative
drift on the ball. Orthogonality follows from the recorded correlations
and the finite pair-coverage check. The 73 modulations of each seed
give a full Hilbert–Schmidt orthogonal basis of 2701 symmetric unitaries.

By Girard et al., Theorem 19(1), the basis gives the uniform
2701-term decomposition of the symmetric Werner–Holevo channel.
The Choi rank is $73(73+1)/2=2701$, which is also a lower bound for
every finite mixed-unitary decomposition of the channel. This settles
the order-73 case. The conjecture for all positive dimensions remains open.
[Girard et al., Theorem 19(1)](https://arxiv.org/pdf/2003.14405)

## Tensor phase factorization for graph Schur channels

For a connected simple graph on r vertices, use a real frame with
one coordinate vector per vertex and the normalized sum of the two
coordinate vectors per edge. Its Gram matrix defines a Schur channel
of Choi rank r. A positive-weight unitary branch is diagonal, and
its phase vector lies in the frame range. The edge sums force a
phase step of plus or minus i. Thus mixed-unitarity is equivalent
to bipartiteness, including for every tensor power.

In a bipartite graph, divide out the two coloring phases. The
remaining signs on vertex strings satisfy a multiplicative square
identity when edge rows are used in two coordinates. Connectivity
then makes every phase vector on every tensor power a product of
one-block phases. A record can still correlate its choices across
blocks. Its exact law is characterized by the tensor moment of the
sign projectors being the identity.

For odd r, each merged record atom on N blocks has probability
at most 1/(r+1)^N. The test uses the squared inner product of two
sign vectors, which is at least one and equals r² on the same
sign class. A real Hadamard matrix of order r+1 supplies a law
attaining the resulting entropy and alphabet bounds. In the
three-vertex case the four sign projectors determine the entire
law. The five-level path channel has Choi rank 3^N and mixed-unitary
rank 4^N on N copies. Its merged record is uniquely uniform.
The five-sign case has one-block minimum eight. Three blocks
have exact alphabet size 256, compared with 512 for independent
optimal one-block records. Two pair characters in each block give
64 equiprobable classes on three blocks. Each class needs at least
four atoms by the mass bound. A cyclic construction driven by two
independent even-parity sign vectors realizes the required 256
atoms and has entropy eight bits. Thus the regularized minimum
Shannon entropy per block is between log 6 and (8/3) log 2.
[Three-block proof and integer certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7491519598)

Every three-block correcting law with exactly 256 merged records is
uniform and has eight bits of Shannon entropy, or 8 log 2 nats.
Every choice of a triangle statistic in each block gives 64 equal-mass
classes, each containing exactly four support points at this minimum.
The uniform law on the same support therefore satisfies every measured
moment, since the triangle characters cover them all. Two distinct
feasible weightings on a minimum support would extend along their
affine line until an atom vanished, contradicting support minimality.

The exact two-block record alphabet lies between 49 and 64. For a
hypothetical 48-point support, the same equality argument forces
uniformity and permits integer-valued projections onto first-block
words after conditioning on a second-block triangle class. The moment
and atom bounds force these counts to be 2 once, 1 ten times and 0
five times. The ten triangles and their four classes thus give exactly
40 triangle coincidences. Yet the 48 support points in 16 first-block
rows give at least 48 within-row pairs, each counted by at least one
triangle. This contradiction excludes 48. Independent optimal
one-block records give the upper bound 64.
[Uniformity and two-block alphabet proof](https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7493746495)

For two distinct records on $N$ blocks that differ in $k$ blocks,
with $1\le k\le N$ and Hamming distance four in every differing block,
their maximum combined probability, over all feasible weighted laws, is
$6^{-(N-k)}\,2/(6^k+2^k)$. The upper bound factors a sum of two
products of nonnegative measured functions in the differing blocks
and a one-atom test in each common block. For equality, reduce each
differing block to the count of minus signs among its four flipped
coordinates. The target tensor moment admits a nonnegative mixture
of these count words by the binomial theorem, with probability
$1/(6^k+2^k)$ at each endpoint before the common blocks are added.
[All-copy proof and exact moment check](https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7494557509)

A single differing block at Hamming distance two gives the maximum
$6^{-(N-1)}/4$, detected by a common triangle statistic. If at least
two blocks differ and one has distance two, the maximum is $2/6^N$.
Two rational two-block laws saturate the atom cap at both endpoints
for distance patterns (2,2) and (4,2). Adding a feasible one-block
law conditioned on the prefix preserves all measured tensor moments,
so both records can retain saturation after any number of extensions.
[Distance-two cases and exact certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7494863798)

When all three blocks differ at distance four, the sharp bound is
1/112. The three-block pair bounds and
a nonnegative Fourier coefficient certificate limit the number of
atoms of mass above 1/224 to 176. Majorization within each of the
64 uniform classes then strengthens the Shannon lower bound.
With natural logarithms, put $\varphi(u)=-u\log u$, with
$\varphi(0)=0$, and
$B=176\varphi(1/216)+16\varphi(1/224)+58\varphi(1/576)
+\varphi(23/12096)+5\varphi(1/448)$.
Then $B\le H_3\le8\log2$ in nats, and
$B/\log2>7.91530895262757$ bits. Thus any entropy below eight bits
requires more than 256 merged labels. The unrestricted minimum $H_3$ and
the regularized Shannon entropy remain open. Relating the entropy to
reset work uses the specified isothermal memory model.
[Full entropy proof and exact verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7493860663)

Proposition 12 gives the toroidal characterization. The rank-three,
four-outcome matrix in Example 16 is the principal submatrix of the
three-vertex path formed by removing one edge row and permuting
indices. Example 18 tensors that four-by-four matrix with an
independent diagonal factor and exhibits a strict loss of
multiplicativity. In the connected graph the added edge fixes the
relative phase needed for the factorization. The one-block odd-order
atom bound also appears in the pairwise-independent setting.
[Source, §5](https://arxiv.org/html/2003.14405#S5)
[Pairwise-independent atom bound](https://arxiv.org/abs/2006.00516)
[Proof, exact checks and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1779)

## Chirped construction in order 69

Ma's *Symmetric Unitary Orthogonal Bases in Odd Dimensions*,
Hexagon 2611.00505v1, §2, Theorem 5 (p. 3), factors the
Hilbert–Schmidt pairing of chirped circulants into a seed pairing and
a quadratic character sum. Proposition 12 (p. 7) gives an orbit
reduction in prime order. The order-69 construction uses the Gram
factorization over the composite ring $\mathbb Z/69\mathbb Z$, with four
seed layouts and multiplicative orbits of lengths 22, 11, 1 and 1.
Ma's Theorem 10 (p. 5) certifies odd orders through 67.
[Ma, Theorems 5 and 10 and Proposition 12](https://zenodo.org/records/24246318/files/paper.pdf)

The 32 recorded correlations give 63 real equations in 63 real
Cayley coordinates. The midpoint self-correlation is real by the
orbit involution, so it contributes one equation. Integer replay and
the analytic derivative drift bound certify a unique zero on the
closed sup-norm ball of radius $2^{-30}$ about the dyadic center.
At this zero, the recorded equations and finite pair coverage make
the 35 shifted seeds orthogonal. Their 69 modulations give 2415
Hilbert–Schmidt orthogonal symmetric unitaries spanning the complex
symmetric matrix space.

By Girard et al., Theorem 19(1), this basis yields a uniform
2415-term decomposition of $X\mapsto(\operatorname{tr}(X)I+
X^\mathsf{T})/70$. The Choi rank is $69(69+1)/2=2415$ and gives the
matching lower bound for every finite mixed-unitary decomposition.
The theorem establishes the order-69 case of the rank conjecture.
The all-dimension conjecture remains open.
[Girard et al., Theorem 19(1)](https://arxiv.org/pdf/2003.14405)
