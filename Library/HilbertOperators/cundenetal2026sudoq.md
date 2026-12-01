---
bibkey: cundenetal2026sudoq
title: "Reconstruction and geometry of 4 × 4 quantum Sudoku"
authors: Fabio Deelan Cunden, Paolo Facchi, Roberto La Scala, Marilena Ligabò, Karol Życzkowski
year: 2026
doi: 10.48550/arxiv.2611.29420
url: https://arxiv.org/abs/2611.29420v1
claim: Theorem 7.2(1) proves that the ordered first-block probabilities determine a size-two quantum Sudoku up to labelled common-unitary conjugation. Section 9 asks for higher-order analogues.
strata_touched:
  - D5/S3/Quantum/LatinSquares/SudoQFirstBlockRefutation
license: citation-only
triage: anchor
---

# First-block reconstruction of quantum Sudoku

## Verified locator

- DOI: https://doi.org/10.48550/arxiv.2611.29420
- URL: https://arxiv.org/abs/2611.29420v1

Definition 2.1 on p. 4 uses an array of rank-one orthogonal projections
on a complex Hilbert space of dimension $N^2$. Each row, column and block
sums to the identity. Definition 2.2 uses a single common unitary acting
on the projections at their original cell labels.

Definition 7.1 on p. 14 fixes the first-block basis in block order. Its
Eq. (7.1) is $p_{r,c}(2(s-1)+t)=\operatorname{tr}(P_{s,t}P_{r,c})$
at block side two. Theorem 7.2(1) on p. 15 states “$P\equiv P'$ if and
only if $p=p'$.” Section 9 Question (1) on p. 24 asks “Do Theorems 3.1,
4.5 and 7.2 have analogues for $N\ge3$?” [Fixed original](https://arxiv.org/pdf/2611.29420v1)

The paired residue coordinates $(a,b)$ and $(c,d)$ identify the source
row and column by the one-based indices $Na+b+1$ and $Nc+d+1$, using
representatives in $[0,N-1]$. The measurement outcome $(s,t)$ is the
projection at cell $((0,s),(0,t))$ and has one-based outcome index
$Ns+t+1$. The Lean answer concerns the direct injectivity implication
of Theorem 7.2(1) for every $N\ge3$.

## Related literature

Proposition 17 and Eq. (11) of Paczos et al. give the tensor construction
with arbitrary families of unitaries. The chosen rank-one phase shift
in block column one gives a nonreal cyclic trace together with its
conjugate. Chien and Waldron, Theorem 3.2 and Corollary 4.1, treat cycle
products as invariants of projective unitary equivalence of finite
frames. [Paczos et al.](https://arxiv.org/pdf/2106.02967v2) · [Chien and Waldron](https://arxiv.org/pdf/1312.5393v1)
